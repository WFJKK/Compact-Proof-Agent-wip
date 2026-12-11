"""The prompt of a free run's proof rounds (core/open_lane/workflow.py, mode free), and what the run gives the
agent beside it.

A free run has one kind of round. Its agent chooses the order of Python and Lean itself, has the seven tools in
every round, and is told one thing to raise: the cost of finishing. The prompt is the template
core/agent/prompts/open_lane_free_v1.md, in two parts as every template (the first sent every round, the second
rebuilt), and this module fills its slots from the run:

  part 1  the network (its id, sizes, protected module, inputs and outputs), labelled examples, the model's code,
          a first tool call, what to prove, the evaluator's numbers, the exact definitions, the tools, the
          workspace and where the checker contract is;
  part 2  the round, the best scored proof (or brute force), the recent receipts, what earlier rounds left, and
          the session's budgets.

What the agent is not told in words is what the network does (docs/decisions/agent-told-nothing.md). It gets
labels as data: a few labelled inputs in the prompt, and run_python's `label_inputs`, which labels the inputs
the agent passes (core/open_lane/session.py). The model folder's task.py, which computes them, is never shown.

The checker contract (what a checker may use, the limits, the run, the submission format) is not pasted into the
prompt: it is a file the agent reads, guide/checker.md, written into every session of a free run from
core/agent/prompts/open_lane_free_guide_v1.md. The check before a run scans it as it scans the prompt.
"""

from __future__ import annotations

from pathlib import Path

import numpy as np

from ..agent.build_prompt import CHARS_PER_TOKEN, TEMPLATES, Prompt, PromptError, fill, forbidden, load_template
from ..archive import RunDir
from ..model_folder import ModelFolder
from ..scoring import fallback_cost_per_input, finishing_detail, frontier, gamma_of
from . import covered, libraries
from . import surface as surfaces
from . import workflow

GUIDE_TEMPLATE = "open_lane_free_guide_v1"
GUIDE_PATH = "guide/checker.md"
EXAMPLES = 8  # labelled inputs in the prompt
QUICKSTART_ROWS = 4  # of them, the rows the first tool call passes
RECENT = 12  # submissions listed in part 2, the latest
MAX_NOTES_CHARS = 12_000

# The statement the service builds for a checker, plain and with a plan: on tokens, and on real inputs.
STATEMENTS = {
    False: ("    theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
            "        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task",
            "    theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
            "        CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task"),
    True: ("    theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
           "        QuantileBounds task.bins w →\n"
           "        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task",
           "    theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
           "        QuantileBounds task.bins w →\n"
           "        CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task"),
}
CORRECT = "An input is correct when the logit of its target label strictly exceeds every competing logit."
WHAT_TO_PROVE = {
    False: (CORRECT + " Prove that for any weights, certificate, and optional plan, if your checker returns C, then "
            "C ≤ numCorrect graph w task. On the supplied weights this certifies accuracy of at least C/T."),
    # the statement first, then one way to it (the owner, 10 December 2026: the claim is a probability, and the
    # prompt names no method as the usual one)
    True: (CORRECT + " Prove that for any weights whose table of cut-point bounds is right, any certificate, and optional "
           "plan, if your checker returns C, then CellsBound C graph w task, which says C/T ≤ P(correct): the network "
           "answers its random input correctly with probability at least C/T. Any proof of this statement is accepted. "
           "Counting cells is one way: a cell is one bin per position and has probability 1/T, so C cells on which every "
           "real input is correct give the bound; prove C ≤ numCellsRight graph w task and end with cellsBound_of_le. On "
           "the supplied weights this certifies a probability of a correct answer of at least C/T."),
}
SPEC_FILES = {
    False: "CompactCheck/Spec.lean (the network's computation over the rationals and the reals, and what correct means)",
    True: ("CompactCheck/SemanticsReal.lean (the network's computation on real numbers), CompactCheck/CorrectReal.lean "
           "(what correct means), CompactCheck/CellCount.lean (`CellRight` and `numCellsRight`, which count cells) and "
           "CompactCheck/SpecReal.lean (the probability of a correct answer and what a count of cells claims)"),
}
SOUND_WORDS = {
    False: "it never counts more inputs than the network answers correctly",
    True: ("as long as the weights' table of cut-point bounds is right, the count divided by the number of cells is at "
           "most the probability of a correct answer"),
}
PROOF_HINT = {
    False: "",
    True: ("\nA checker that counts cells proves `n ≤ numCellsRight graph w task` and ends with `cellsBound_of_le` "
           "(CompactCheck/SpecReal.lean); the claim itself is a probability, and any proof of it is allowed.\n"),
}
TABLE_TEST = {
    False: "",
    True: ("\nBefore the run the service tests the network's table of cut-point bounds in exact arithmetic "
           "(quantileBoundsOk), which makes the table hypothesis true of the network.\n"),
}
EXAMPLE_WORDS = {
    False: "a scored brute-force proof (the baseline you should beat): its checker and its soundness theorem are all of it.",
    True: ("a scored proof that goes through every cell with a test of one cell that accepts none, so it certifies "
           "nothing: its checker and its soundness theorem are all of it. What establishes that the network is right on "
           "a cell is yours to build."),
}


def is_real(cfg: dict) -> bool:
    return workflow.is_real(cfg)


def the_network(entries: list[dict]) -> dict:
    """A free run's prompt is about one network."""
    if len(entries) != 1:
        raise PromptError(f"a free run (open_lane.workflow_mode free) has one network; this one has {len(entries)}: name one in `networks`")
    return entries[0]


def _num(x) -> str:
    x = float(x)
    return f"{x:,.0f}" if x.is_integer() else f"{x:,.6g}" if x < 1000 else f"{x:,.1f}"


# the network ---------------------------------------------------------------------------------

def protected_module(cfg: dict, network: str) -> str:
    """The protected module of the network, as the Lean project's own script names it."""
    from .lock import LockError, protected_names

    try:
        name = protected_names(_project(cfg), network, 0)["network"]
    except LockError:
        name = None
    if not name:
        return "Protected.N_<network> (lean_check's answer names it, `protected_module`)"
    return f"`import Protected.{name}`, which holds `graph`, `weights` and `task` in the namespace `Protected.{name}`"


def _project(cfg: dict) -> Path:
    from .prompt import lean_project

    return lean_project(cfg)


def input_space(folder: ModelFolder, entry: dict) -> str:
    space = folder.input_space(entry["setting"])
    n, total = len(space), int(entry["n_inputs"])
    encoding = folder.task.ENCODING
    if encoding == "real":
        return (f"{n} real numbers per input, each drawn independently from the standard normal distribution; the model "
                f"reads them as a tensor of shape (batch, {n}, 1). For counting, each number's line is cut into {space[0]:,} "
                f"bins of equal probability and one bin per position is a cell: T = {space[0]:,}^{n} = {total:,} cells")
    sizes = (f"each a token from 0 to {space[0] - 1}" if len(set(space)) == 1 else
             "position p a token below " + ", ".join(str(v) for v in space))
    power = f"{space[0]:,}^{n} = " if len(set(space)) == 1 else ""
    return (f"{n} positions, {sizes}; the model reads them one-hot encoded, a tensor of shape (batch, {n}, {space[0]}): "
            f"T = {power}{total:,} inputs")


def n_outputs(folder: ModelFolder, entry: dict) -> int:
    """The number of logits, read off the model itself: its output on one input."""
    import torch

    setting = entry["setting"]
    space = folder.input_space(setting)
    try:
        with torch.no_grad():
            out = folder.build(setting)(folder.encode(np.zeros((1, len(space)), dtype=np.int64), setting))
        return int(out.shape[-1])
    except Exception as exc:
        raise PromptError(f"the model of {folder.name} could not be run for its number of outputs: {exc!r}") from exc


def example_rows(cfg: dict, folder: ModelFolder, entry: dict, n: int = EXAMPLES) -> tuple[np.ndarray, np.ndarray]:
    """n inputs drawn with the run's seed and their labels: tokens, or real numbers to two decimals (no two equal
    in a row). The labels are the model folder's (task.label), computed here and given as data."""
    rng = np.random.default_rng([int(cfg.get("seed") or 0), 20261204])
    setting = entry["setting"]
    space, sizes = folder.input_space(setting), folder.sizes(setting)
    if folder.task.ENCODING == "real":
        rows = []
        while len(rows) < n:
            row = np.round(rng.standard_normal(len(space)), 2)
            if len(set(row.tolist())) == len(space):
                rows.append(row)
        x = np.array(rows, dtype=np.float64)
    else:
        x = np.stack([rng.integers(0, v, size=n) for v in space], axis=1).astype(np.int64)
    return x, np.asarray(folder.task.label(x, sizes)).astype(np.int64)


def _row(row) -> str:
    return "[" + ", ".join(f"{v:g}" if isinstance(v, float) else str(v) for v in row) + "]"


def labeled_examples(x: np.ndarray, y: np.ndarray) -> str:
    return "; ".join(f"{_row(r)} -> {int(lab)}" for r, lab in zip(x.tolist(), y.tolist()))


def quickstart(folder: ModelFolder, entry: dict, x: np.ndarray) -> str:
    """A first run_python call: the weights into the model, the model on a few inputs, its answers beside the labels."""
    cls = folder.module_class.__name__
    space = folder.input_space(entry["setting"])
    if folder.task.ENCODING == "real":
        encode = "x = torch.as_tensor(label_inputs, dtype=torch.float32).unsqueeze(-1)  # (batch, positions, 1)"
    else:
        encode = (f"x = torch.nn.functional.one_hot(torch.as_tensor(label_inputs), num_classes={space[0]}).float()"
                  "  # (batch, positions, tokens)")
    rows = "[" + ", ".join(_row(r) for r in x[:QUICKSTART_ROWS].tolist()) + "]"
    code = "\n".join([
        "import torch",
        f"from model import {cls}",
        "",
        f"net = {cls}(**info[\"sizes\"])",
        "net.load_state_dict({k: torch.as_tensor(v) for k, v in weights.items()})",
        encode,
        "with torch.no_grad():",
        "    logits = net(x)",
        "pred = logits.argmax(-1).numpy()",
        "for row, p, y in zip(label_inputs.tolist(), pred, labels):",
        "    print(row, \"prediction\", int(p), \"label\", int(y))",
        "print(\"agreement\", float((pred == labels).mean()))",
    ])
    return (f"run_python(network=\"{entry['id']}\", label_inputs={rows}, code=<the code below>)\n"
            "```python\n" + code + "\n```")


def quickstart_code(text: str) -> str:
    """The code of a quickstart, without its frame (for the test that runs it)."""
    return text.split("```python\n", 1)[1].rsplit("\n```", 1)[0]


# the evaluator's numbers ---------------------------------------------------------------------

def evaluator(cfg: dict, entry: dict, records: list[dict] | None = None) -> dict:
    """T, K, E, B and c of the network, as the run's score uses them (core.scoring), with where K and c come from."""
    if cfg.get("metric") != "cost_of_finishing":
        raise PromptError("a free run is scored on the cost of finishing (metric: cost_of_finishing)")
    if entry.get("real_correct") is None or not entry.get("B"):
        raise PromptError(f"{entry['id']} has no reference count of correct inputs or no B: the cost of finishing needs both")
    c, how = fallback_cost_per_input(entry, records)
    real = is_real(cfg)
    sample = entry.get("real_sample") or {}
    if real:
        kind = (f"an estimate: the probability of a correct answer, {100 * entry['real_accuracy']:.3f}% on "
                f"{sample.get('inputs', 0):,} inputs drawn from the normal, times T; no count of cells reaches it, since a "
                "cell whose inputs do not all have one label is never right everywhere")
        source = "B / T, the price of settling one cell on its own with its share of E"
    else:
        kind = "exact: the network run on every input"
        source = ("B / T" if how.startswith("estimate") else "the charge of one input checked on its own")
    return {"T": int(entry["n_inputs"]), "K": int(entry["real_correct"]), "E": int(entry["E"]), "B": entry["B"], "c": c,
            "gamma": gamma_of(entry), "reference_kind": kind, "c_source": source}


def arithmetic(ev: dict, count: int, length: int) -> dict:
    """What follows from a count and a length: the fraction, the finishing cost and the score of that proof
    alone, and whether it beats the best finishing cost this session began with."""
    left = max(0, ev["K"] - int(count))
    F = int(length) + ev.get("gamma", 1.0) * ev["c"] * left
    counts = int(count) > 0  # a proof that certifies nothing never enters the score (core.scoring.frontier)
    out = {"fraction": int(count) / ev["T"], "length": int(length), "finishing_cost": F,
           "score": max(1.0, ev["B"] / F) if counts and F > 0 else 1.0, "left_uncertified": left}
    if ev.get("best_F") is not None:
        out["best_finishing_cost_before"] = ev["best_F"]
        out["improves"] = bool(counts and F < ev["best_F"])
    if not counts:
        out["note"] = "a proof that certifies nothing does not enter the score"
    return out


def metric_definitions(cfg: dict, folder: ModelFolder, entries: list[dict], spec: str) -> str:
    real = is_real(cfg)
    files = "CompactCheck/CorrectReal.lean and CompactCheck/SpecReal.lean" if real else "CompactCheck/Spec.lean"
    plain, planned = STATEMENTS[real]
    return (f"Lean, from {files}:\n{spec}\n"
            "The statement the service builds for your checker D, which your soundness theorem must match exactly:\n"
            f"{plain}\nand for a checker with a plan, D : List Nat → Checker:\n{planned}\n"
            "Python, from a receipt's count C, its bill and its certificate:\n"
            "```python\n"
            "L = E + bill + len(certificate)   # full length; a plan is not charged\n"
            "F = L + gamma * c * max(0, K - C) # finishing cost\n"
            "score = B / min(B, best_F)        # best_F: the least F over your scored receipts; 1.0 with none\n"
            "fraction = C / T                  # certified\n"
            "```")


# the tools and the workspace -----------------------------------------------------------------

def library_tools(libs: list[dict]) -> str:
    if not libs:
        return ""
    names = ", ".join(f"{lib['title']} (\"{lib['name']}\")" for lib in libs)
    return (f" With `library`, search_library searches a whole library of proved theorems instead: {names}. read_file "
            "reads its files, and what a library proves you may import and need not prove again.")


# How to use the libraries, in the owner's words (8 December 2026, the third sentence his of 11 December): freely,
# with the ideas from the weights. In the closing paragraph of the proof agent's first part, which the wrongness agent
# shares, and in the supervisor's third step.
LIBRARY_USE = ("The libraries hold general mathematics, proved once. Use them freely for the steps of your argument. They "
               "know nothing about this network: the ideas must come from its weights, and the libraries may prove them "
               "cheaply. Study how this network computes, form ideas of your own from its weights, and use the libraries "
               "to prove them.")


def library_use(libs: list[dict]) -> str:
    """The sentences on how to use the libraries, after a space; nothing in a run that offers none."""
    return " " + LIBRARY_USE if libs else ""


# The supervisor's second step, in a run that offers MechLib (either view): the owner's words of 11 December, that
# inspiration may also come from MechLib. The index is served in both views, cut to the files the view holds.
LIBRARY_IDEAS = "Inspiration may also come from MechLib: MechLib/INDEX.md lists what it proves."


def library_ideas(libs: list[dict]) -> str:
    """The supervisor's sentence on MechLib as a source of ideas, after a space; nothing in a run without MechLib."""
    return " " + LIBRARY_IDEAS if any(lib.get("title") == "MechLib" for lib in libs) else ""


def workspace_map(cfg: dict, surface: dict, libs: list[dict], covered_line: str | None = None) -> str:
    ol = cfg["open_lane"]
    lines = [
        "- Candidate/<Name>.lean: your Lean modules. lean_check saves and compiles one; read_file reads it. The modules of "
        "accepted submissions and your unfinished modules are in the next round's workspace.",
        f"- py/: your Python workspace, kept across calls and rounds (up to {ol['python_workspace_mb']:g} MB in "
        f"{ol['python_workspace_files']:,} files). What run_python code leaves in py/ stays; read_file reads its text files.",
        f"- Research/: the run's research folder, kept across rounds (up to {ol['research_workspace_mb']:g} MB in "
        f"{ol['research_workspace_files']:,} files). research_write writes a text file, research_list lists, read_file reads; "
        "run_python is given `files` to read and keeps the `outputs` its code writes at out/Research/.... Keep a running "
        "account in Research/notes.md. Nothing in the folder is checked or counted.",
        f"- {GUIDE_PATH}: the checker's rules (read_file).",
        surfaces.describe(surface),
    ]
    if covered_line:  # which inputs the best proof certifies, as code (core.open_lane.covered)
        lines.insert(2, covered_line)
    if libs:
        lines.append(libraries.describe(libs))
    return "\n".join(lines)


def checker_references(cfg: dict, surface: dict) -> str:
    real = is_real(cfg)
    ol = cfg["open_lane"]
    example = (f"- {ol['example']}: the worked example, {EXAMPLE_WORDS[real]}" if _served(cfg, surface, ol["example"]) else
               f"- The worked example is at the end of {GUIDE_PATH}.")
    return "\n".join([
        f"- {GUIDE_PATH}: the rules in full. What you submit, the exact statement, the plan, what a checker may use, the "
        "limits (description size, last bits, compiled code), the run and its preview, the submission format, and notes on "
        "this network. Read it before you write a checker.",
        "- CompactCheck/CountedOps.lean and CompactCheck/Counted.lean: the interface a checker is written against and the "
        "counting interpreter, with every operation's price.",
        example,
    ] + ([KIT_LINE] if surfaces.kit(ol) else []))


# The checker kit's line among the references for checkers, in a run that offers it (open_lane.kit).
KIT_LINE = ("- CompactCheck/Kit.lean and CompactCheck/Kit/: what a soundness proof needs before it can say anything about "
            "the network, proved once: what each counted operation returns and charges, rules for do blocks, if and for "
            "loops, and the step from a checker's count to a count of inputs (Kit/Logic.lean, Kit/Counting.lean); what "
            "each operation of a graph computes, with tensors written as functions of their multi-indices, and right "
            "answers from the logits (Kit/Graph.lean); and, on real inputs, the endings through the probability of a "
            "set of inputs (Kit/Real.lean). Import CompactCheck.Kit; CompactCheck/Kit/Example.lean shows two loops "
            "proved with it, and CompactCheck/Kit/GraphExample.lean the output of a small graph.")


def _served(cfg: dict, surface: dict, rel: str) -> bool:
    return surfaces.served(surface, _project(cfg), rel) is not None


def guide_text(cfg: dict, folder: ModelFolder, entries: list[dict]) -> str:
    """guide/checker.md: the checker contract of this run, the same in every round."""
    from .prompt import (KNOWLEDGE_TEXT, _read, elide_repeats, lean_block, protected_interface, protected_interface_real,
                         second_example_text)

    entry = the_network(entries)
    real = is_real(cfg)
    ol = cfg["open_lane"]
    surface = surfaces.of_run(cfg)
    libs = libraries.of_run(cfg)
    project = _project(cfg)
    units = ("cell", "cells") if real else ("input", "inputs")
    plain, planned = STATEMENTS[real]
    more = [rel for rel in list(surface.get("pasted") or []) + list(ol.get("extra_sources") or [])]
    more = list(dict.fromkeys(more))
    note = " ".join(str(surface.get("pasted_note") or "").split())
    more_text = ""
    if more:
        more_text = "\n\nFurther sources of this run, read the same way: " + ", ".join(more) + "." + (f" {note}" if note else "")
    if _served(cfg, surface, ol["example"]):
        example_path, example_words = ol["example"], EXAMPLE_WORDS[real]
    else:  # a run whose surface does not serve the example's file: its text, here
        example_path = "The worked example"
        example_words = EXAMPLE_WORDS[real] + "\n\n" + lean_block(elide_repeats(_read(project, ol["example"], surface)))
    second = second_example_text(ol.get("second_example"))
    notes = (ol.get("notes") or "").strip()
    values = {
        "SOUND_WORDS": SOUND_WORDS[real], "TABLE_TEST": TABLE_TEST[real],
        "PROTECTED_INTERFACE": protected_interface_real() if real else protected_interface(workflow.instance(cfg)),
        "LIBRARY_IMPORTS": "".join(f", {lib['title']}" for lib in libs if lib["title"] != "Mathlib"),
        "WEIGHT_CONDITION": " that holds a right table of cut-point bounds" if real else "",
        "SPEC_FILES": SPEC_FILES[real], "STATEMENT": plain, "STATEMENT_PLAN": planned, "PROOF_HINT": PROOF_HINT[real],
        "UNIT": units[0], "UNITS": units[1], "MORE_SOURCES": more_text,
        "KNOWLEDGE": KNOWLEDGE_TEXT[ol.get("knowledge", "minimal")],
        "MODEL_NOTES": ("\nNotes on this network:\n" + notes) if notes else "",
        "SUBMIT_EXAMPLE": (f"    submit_candidate(network=\"{entry['id']}\", modules=[\"Candidate/MyChecker.lean\"],\n"
                           "                     scored={\"checker\": \"Candidate.MyChecker.D\", "
                           "\"sound\": \"Candidate.MyChecker.D_sound\", \"certificate\": []})"),
        "EXAMPLE_PATH": example_path, "EXAMPLE_WORDS": example_words + (("\n\n" + second) if second else ""),
    }
    return fill((TEMPLATES / f"{GUIDE_TEMPLATE}.md").read_text(), values)


def guide_files(cfg: dict, folder: ModelFolder, entries: list[dict]) -> dict[str, str]:
    """The files a free run's sessions hold for the agent to read, by path."""
    return {GUIDE_PATH: guide_text(cfg, folder, entries)}


# part 1 --------------------------------------------------------------------------------------

def static_values(cfg: dict, folder: ModelFolder, entries: list[dict], records: list[dict] | None = None,
                  covered_line: bool | str = True) -> dict:
    """covered_line: True for the workspace line on py/covered.py, False for none, or the lines to show in its
    place (a session after the proof agent: core.open_lane.roles)."""
    from .prompt import REAL_SPEC, _read, lean_block

    entry = the_network(entries)
    real = is_real(cfg)
    surface = surfaces.of_run(cfg)
    libs = libraries.of_run(cfg)
    project = _project(cfg)
    ev = evaluator(cfg, entry, records)
    x, y = example_rows(cfg, folder, entry)
    spec = ("\n".join(lean_block(_read(project, rel, surface)) for rel in REAL_SPEC) if real else
            lean_block(_read(project, "CompactCheck/Spec.lean", surface)))
    outputs = n_outputs(folder, entry)
    return {
        "UNIT": "cell" if real else "input", "UNITS": "cells" if real else "inputs",
        "NETWORK_ID": entry["id"],
        "SIZES": ", ".join(f"{k}={v}" for k, v in folder.sizes(entry["setting"]).items()),
        "PROTECTED_MODULE": protected_module(cfg, entry["id"]),
        "INPUT_SPACE": input_space(folder, entry),
        "OUTPUT_SPACE": f"0 to {outputs - 1}, one logit each",
        "LABELED_EXAMPLES": labeled_examples(x, y),
        "MODEL_SOURCE": "```python\n" + folder.source().rstrip() + "\n```",
        "MODEL_QUICKSTART": quickstart(folder, entry, x),
        "WHAT_TO_PROVE": WHAT_TO_PROVE[real],
        "T": f"{ev['T']:,}", "K": f"{ev['K']:,}", "REFERENCE_KIND": ev["reference_kind"], "E": f"{ev['E']:,}",
        "B": _num(ev["B"]), "C_UNIT": f"{ev['c']:.10g}", "C_SOURCE": ev["c_source"], "GAMMA": f"{ev['gamma']:g}",
        "METRIC_DEFINITIONS": metric_definitions(cfg, folder, entries, spec),
        "LIBRARY_TOOLS": library_tools(libs), "LIBRARY_USE": library_use(libs),
        # the line on py/covered.py is for a session that may submit a proof of correct inputs (core.open_lane.roles)
        "WORKSPACE_MAP": workspace_map(cfg, surface, libs, covered_line if isinstance(covered_line, str) else
                                       covered.prompt_line(real, folder.input_space(entry["setting"])) if covered_line else None),
        "CHECKER_REFERENCES": checker_references(cfg, surface),
    }


def not_told(folder: ModelFolder, texts: dict[str, str]) -> None:
    """The agent gets labels as data and is never told in words what the correct output is: a text that holds the
    model folder's own name for its label (task.GROUP_LABEL) or its account of the task (task.DESCRIPTION) is
    refused, as open_lane.task_text is (core.open_lane.prompt.task_text)."""
    said = [str(t).strip().lower() for t in (getattr(folder.task, "GROUP_LABEL", None), getattr(folder.task, "DESCRIPTION", None))
            if isinstance(t, str) and t.strip()]
    for name, text in texts.items():
        flat = " ".join(text.lower().split())
        if any(" ".join(t.split()) in flat for t in said):
            raise PromptError(f"{name} says in words what the correct output is: a free run gives labels as data only")


def shown_texts(cfg: dict, folder: ModelFolder, entries: list[dict]) -> dict[str, str]:
    """What a free run's proof rounds show the agent, for the check before a run: the prompt's first part filled,
    the second as a template, and the files it is given to read."""
    part1_t, part2_t = load_template(workflow.TEMPLATE_FREE)
    shown = {"the free prompt's first part": fill(part1_t, static_values(cfg, folder, entries)),
             "the free prompt's second part (its template)": part2_t}
    for path, text in guide_files(cfg, folder, entries).items():
        shown[f"the file {path} of a free run's sessions"] = text
    not_told(folder, shown)
    from .session import tool_table

    table = libraries.extend_tools(tool_table(True, True, True), libraries.of_run(cfg))  # as the sessions have them
    shown["the free run's tools, as their definitions describe them"] = "\n".join(
        f"- {name}: {spec['description']} " + " ".join(str(v.get("description") or "") for v in spec["schema"]["properties"].values())
        for name, spec in table.items())
    return shown


# part 2 --------------------------------------------------------------------------------------

def incumbent(cfg: dict, entry: dict, records: list[dict], ev: dict) -> tuple[str, float]:
    """The best scored proof so far, or brute force; and the finishing cost to beat."""
    unit = "cells" if is_real(cfg) else "inputs"
    # the agent's own proofs: a baseline the pipeline checked before the rounds (round 0) is brute force itself
    points = [p for p in frontier(records).get(entry["id"], []) if p["round"] >= 1]
    d = finishing_detail(points, entry, records)
    B = ev["B"]
    if d is None:
        return (f"the brute-force baseline. No scored proof yet: C = 0, F = B = {_num(B)}, score 1.000."), B
    where = ""
    for p in points:
        if p["length"] == d["length"] and p["certified"] == d["certified"]:
            r = next((r for r in records if r.get("record_id") == p["record_id"]), {})
            where = f" (round {p['round']}, submission {r.get('submission')})"
            break
    line = (f"C = {d['certified']:,} of T = {ev['T']:,} {unit} ({100 * d['certified'] / ev['T']:.3f}%; K = {ev['K']:,}), "
            f"L = {d['length']:,}, F = L + γ × c × {d['uncovered']:,} = {_num(d['total'])}")
    if d["total"] >= B:
        return (f"the brute-force baseline, F = B = {_num(B)}, score 1.000. Your best scored proof{where} does not beat it: "
                f"{line}."), B
    return f"a scored proof{where}: {line}, score {B / d['total']:.3f} (B = {_num(B)}). Beat F = {_num(d['total'])}.", d["total"]


def recent_receipts(cfg: dict, entries: list[dict], run: RunDir, records: list[dict], ready) -> str:
    from .prompt import earlier_receipts, receipts_text

    text = receipts_text(records, entries, cfg["metric"], ready, is_real(cfg))
    lines = text.splitlines()
    if len(lines) > RECENT:
        text = f"({len(lines) - RECENT} earlier ones are left out)\n" + "\n".join(lines[-RECENT:])
    earlier = earlier_receipts(run, cfg, entries)  # a continuation's earlier run, listed apart
    text = text + (f"\n\n{earlier}" if earlier else "")
    return ("\n" + text) if "\n" in text else text


def handoff(cfg: dict, run: RunDir, records: list[dict], k: int, session, notes_chars: int, lemma_chars: int) -> str:
    from .prompt import accepted_sources, latest_notes, research_text, workspace_text

    notes = latest_notes(run, k, notes_chars, heading="CLAIM") if notes_chars else "(left out: the prompt was at its size limit)"
    research = research_text(run.path).replace("No candidate records yet.\n", "")  # a free run asks for none
    work = workspace_text(session.state.get("carried"), session.state.get("drafts"), session.state.get("py_files"), is_real(cfg))
    first = k == 1 and notes == "none yet" and research == "The research folder is empty." and work == "none yet"
    if first:
        return "none yet: this is the run's first round, and Research/, py/ and Candidate/ are empty."
    parts = [f"Your answer of the latest round:\n{notes}", f"Research/:\n{research}", f"Workspace:\n{work}"]
    lemmas = accepted_sources(run, records, cfg["shown_top_recipes"], lemma_chars) if lemma_chars else ""
    if lemmas and lemmas.strip() not in ("", "none yet"):
        parts.append(f"Accepted lemmas and proofs, their sources:\n{lemmas}")
    return "\n" + "\n\n".join(parts)


def budgets(cfg: dict) -> str:
    from .prompt import budgets_text

    return ("this round's session has " + budgets_text(cfg["open_lane"]) + ". What a round leaves unused does not pass to "
            "the next")


def build(cfg: dict, folder: ModelFolder, entries: list[dict], run: RunDir, k: int) -> Prompt:
    """The prompt of proof round k of a free run."""
    from .prompt import MAX_LEMMA_CHARS, lock_readiness
    from .session import Session, ToolError

    entry = the_network(entries)
    part1_t, part2_t = load_template(workflow.TEMPLATE_FREE)
    records = [r for r in run.read_archive() if r["round"] < k]
    part1 = fill(part1_t, static_values(cfg, folder, entries, records))
    leaked = [t for t in forbidden(folder) if t in part1]
    if leaked:
        raise PromptError(f"the model folder puts forbidden strings into the prompt: {leaked}")
    not_told(folder, {"the prompt's first part": part1})
    # the round's first session, made now so that the prompt can say what was carried into its workspace; the
    # backend opens the same session (Session.create returns an existing one)
    try:
        session = Session.create(run.round_path(k) / "attempt_0" / "open_lane", cfg, cfg["model"], entries, run.path)
    except ToolError as exc:
        raise PromptError(f"the round's session cannot be made: {exc}") from exc
    unread: list[str] = []
    ready = lock_readiness(run, records, _project(cfg), unread) if cfg["open_lane"].get("seed_check") else None
    ev = evaluator(cfg, entry, records)
    best, best_F = incumbent(cfg, entry, records, ev)
    session.set_evaluator({**{key: ev[key] for key in ("T", "K", "E", "B", "c", "gamma")}, "best_F": best_F,
                           "network": entry["id"]})
    total = int(cfg["rounds_max"])
    values = {"ROUND": k, "TOTAL_ROUNDS": total, "ROUNDS_AFTER_THIS": total - k, "INCUMBENT": best,
              "RECENT_RECEIPTS": recent_receipts(cfg, entries, run, records, ready), "BUDGETS": budgets(cfg)}
    budget = cfg["prompt_budget_tokens"] * CHARS_PER_TOKEN
    lemma_chars, notes_chars = MAX_LEMMA_CHARS, MAX_NOTES_CHARS
    trimmed = []
    while True:
        values["HANDOFF"] = handoff(cfg, run, records, k, session, notes_chars, lemma_chars)
        part2 = fill(part2_t, values)
        if len(part1) + len(part2) <= budget or (lemma_chars == 0 and notes_chars == 0):
            break
        if lemma_chars > 0:
            lemma_chars = 0
            trimmed.append("lemmas")
        else:
            notes_chars = 0
            trimmed.append("notes")
    stats = {"chars": len(part1) + len(part2), "tokens_estimate": (len(part1) + len(part2)) // CHARS_PER_TOKEN,
             "trimmed": trimmed, "template": workflow.TEMPLATE_FREE, "lane": "open", "stalled": False,
             "phase": workflow.FREE, "workflow_mode": workflow.FREE}
    if unread:
        stats["lock_unread"] = unread
    return Prompt(part1, part2, stats)
