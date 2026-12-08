"""The open-lane prompt: the specification, the cost language with its prices, the tools, the scoreboard,
the receipts so far, the agent's accepted lemmas from earlier rounds and its latest notes. No rule
descriptions: the agent is told what a proof is and what it costs, not which argument shapes to use, and
nothing about what works on a network (docs/decisions/agent-told-nothing.md). Every file of the Lean project
that the prompt pastes is read as the run's surface serves it (core.open_lane.surface): in the
minimal-knowledge condition CountedOps.lean is an excerpt without the rules for groups of inputs.

Templates: core/agent/prompts/open_lane_v1.md (the pilot's), open_lane_v2.md (adds the further sources
and the split instance), open_lane_v3.md (the modules carried into the workspace listed instead of the
accepted sources pasted in; the instance as one `decide +kernel` with Lean's recursion limit raised, which
is what the kernel needs to compute a bill of thousands of charges), open_lane_v4.md (for runs over
several networks scored on cost of finishing: the goal is the mechanism shared by seeds and sizes, the
score comes before the rules, the rules of scoring are lists, and there is advice on how to work) and
open_lane_v5.md (one network per run, with what follows its proof rounds) and open_lane_v6.md (v5 with
the work in Python first: a checker is formalised when there is a reason to, and run with #eval for a
provisional count and bill before it is proved; edits to a saved module, the clock, the drafts). Under
the metric cost_of_finishing the scoreboard shows that one score and, per network, the cheapest way to
finish; under the other metrics it is unchanged. Part 1 is the same every round; part 2
is rebuilt from the archive. Building it opens the round's first session, which carries
the earlier rounds' accepted modules into its workspace (core.open_lane.session). The Lean
sources shown (Spec.lean, Counted.lean, CountedOps.lean, the scored example of `open_lane.example`, the
files of `open_lane.extra_sources`) are read from the Lean project the run config names, so the prompt
always matches the service that will check the proof; an excerpt is checked against the Lean project's
file before a run starts.
"""

from __future__ import annotations

import json
import re
import textwrap
from pathlib import Path

from ..agent.build_prompt import CHARS_PER_TOKEN, Prompt, PromptError, fill, forbidden, grid_text, load_template, metric_scores, metric_text
from ..archive import RunDir
from ..model_folder import ModelFolder
from ..scoring import (brute_force_line, finishing_detail, finishing_ratio, frontier, gamma_of, line_certified, run_cost_of_finishing, sampled_note,
                       summarize)
from ..util import REPO_ROOT, read_json
from . import continuation
from . import libraries
from . import research
from . import surface as surfaces
from . import workflow
from .session import Session, ToolError, tool_table

MAX_LEMMA_CHARS = 12000
MAX_NOTES_CHARS = 6000
MAX_REASON = 300
STALL_TEXT = (
    "No submission of the last {n} rounds was accepted. Change the approach rather than refining the last one: "
    "a different account of the computation, a smaller claim that you can prove completely, or a different "
    "shape of checker. Say in WHY IT HELPS what you are changing and why."
)
AIM_TEXT = (
    "Raise the score. It stands at: {scores}. Before writing, weigh several approaches (a better account of "
    "how the network computes, a cheaper checker for the same inputs, covering inputs still uncertified) and "
    "pursue the one you expect to raise it most."
)
# The aim of a run scored on cost of finishing (the geometric mean over its networks).
AIM_FINISHING_TEXT = (
    "Raise the score. It stands at: {scores}. Before writing, weigh several approaches (a better account of "
    "how the network computes, one checker that serves every network and size, a cheaper checker for the same "
    "inputs, covering inputs still uncertified) and pursue the one you expect to raise it most."
)
AIM_UNCOVERED_TEXT = (
    "{n} of the {total} networks still stand at 1.000 (no proof beats brute force there). Under a geometric mean "
    "a given factor counts the same on every network, and a network at 1.000 usually has the largest factor left."
)
# The same aims on real inputs, where a proof counts cells (WORDS below).
AIM_REAL = (("for the same inputs, covering inputs still uncertified", "for the same cells, covering cells still uncertified"),
            ("no proof beats brute force there", "no proof beats the cell-by-cell price there"))


# In a run with a seed check, when the proof the score rests on cannot be taken there.
NOT_READY_TEXT = (
    "The proof your score rests on (length {length:,}) cannot be taken to the seed check as it is: {why} Before "
    "the rounds end, submit it again with the checker and its soundness proof in modules apart from the instance."
)
# the same in a run whose checker the service runs compiled: there is no instance to move, and the reason says what to mend
NOT_READY_TEXT_COMPILED = (
    "The proof your score rests on (length {length:,}) cannot be taken to the seed check as it is: {why} Before "
    "the rounds end, submit it again without that."
)


def not_ready_line(records: list[dict], entries: list[dict], ready: dict | None, compiled: bool = False) -> str:
    """For a run on one network with a seed check: a line for the aim when the best scored proof (the one
    that finishes the network cheapest) cannot be locked; empty otherwise."""
    if ready is None or len(entries) != 1:
        return ""
    entry, best = entries[0], None
    for r in records:
        if r.get("record_id") in ready and r.get("network") == entry["id"]:
            d = finishing_detail([{"length": r["length"], "certified": r["certified"], "n_inputs": entry["n_inputs"]}], entry, records)
            if d is not None and (best is None or d["total"] <= best[0]):
                best = (d["total"], r)
    if best is None or ready[best[1]["record_id"]] is None:
        return ""
    text = NOT_READY_TEXT_COMPILED if compiled else NOT_READY_TEXT
    return text.format(length=best[1]["length"], why=ready[best[1]["record_id"]][:MAX_REASON].rstrip(".") + ".")


def lean_project(cfg: dict) -> Path:
    return Path(cfg["open_lane"]["lean_project"]).expanduser().resolve()


def _read(project: Path, rel: str, surface: dict) -> str:
    """A file of the Lean project as the run's surface serves it: the file, or the run's excerpt of it. What
    the prompt pastes is always something read_file reads as well."""
    p = surfaces.served(surface, project, rel)
    if p is None:
        raise PromptError(f"the {surface['knowledge']}-knowledge surface does not show {rel}, which the prompt would paste "
                          f"(core/open_lane/surface/{surface['knowledge']}/SURFACE.yaml)")
    if not p.is_file():
        raise PromptError(f"the Lean project has no {rel}")
    return p.read_text().rstrip()


def lean_block(text: str) -> str:
    return "```lean\n" + text.rstrip() + "\n```"


def elide_repeats(text: str, keep_first: int = 2, keep_last: int = 1, least: int = 5) -> str:
    """Shorten a run of blank-line-separated paragraphs that differ only in their numbers (an instance split
    into one decided fact per input): the first and last few stay, with a comment saying how many are left
    out. The example's file itself is unchanged; this is only what the prompt shows."""
    paras = text.split("\n\n")
    shape = [re.sub(r"\d+", "#", q.strip()) for q in paras]
    out, i = [], 0
    while i < len(paras):
        j = i
        while j + 1 < len(paras) and shape[j + 1] == shape[i] and shape[i]:
            j += 1
        n = j - i + 1
        if n >= least:
            out += paras[i : i + keep_first]
            out.append(f"-- ... {n - keep_first - keep_last} more of the same form, one per input ...")
            out += paras[j - keep_last + 1 : j + 1]
        else:
            out += paras[i : j + 1]
        i = j + 1
    return "\n\n".join(out)


KNOWLEDGE_TEXT = {
    "minimal": (
        "The interface above is the part of Interp that this run offers. The structure has further fields, kept "
        "for other experiments: a proof whose checker reaches one of them is not counted in this run (the section "
        "on your tools says what the run offers and how you are told). Nor is one that takes an Interp or a Task "
        "apart (a pattern match or `cases` on one binds every field): use their projections, as `I.single` and "
        "`task.label`."
    ),
    "maximum": (
        "This run is the maximum-knowledge condition: a checker may use every field of Interp, including two of "
        "the fixed rules lane's rules for networks beyond linear maps, supplied as operations.\n"
        "I.ginterval graph task box bounds the network over a box of inputs (per position, the tokens lo..hi) "
        "with interval arithmetic and answers true when the label, constant on the box, has a lower bound above "
        "every other output's upper bound; a box whose label is not constant answers false and costs nothing. "
        "It charges what cost-v3 charges an interval leaf: the lookup from the box, per position d for one token "
        "and 2 d (hi - lo + 1) otherwise (d the matrix's columns); every other operation twice the single rule's "
        "price; the final comparison. CostM.ginterval_correct: a true answer means every input of the box is "
        "answered correctly; CostM.ginterval_run_of splits an instance as gsingle_run_of does.\n"
        "I.gtokenIntervals graph task boxes runs the token_interval rule on a list of boxes and returns one "
        "verdict per box (false, at no cost, for a box whose label is not constant). Per box it keeps each "
        "position's rows apart per token for as long as the graph allows (exactly per input where at most one "
        "position varies) and answers true when the label's margin bound is positive. It charges what cost-v3 "
        "charges a proof's token_interval leaves: each leaf's own work to token_interval, and the rows that "
        "depend on their token alone (the lookups and their products with the weights) to tables, once for the "
        "whole list, so one call with all of a proof's boxes pays the least (each further call pays for its rows "
        "again). CostM.gtokenIntervals_correct: one verdict per box, and every input of a box answered true is "
        "answered correctly; certifiedCount_le_numCorrect bounds the count of the inputs of the boxes answered "
        "true when no two boxes share an input (pairwiseApart) and each lies in the space (fits). An instance "
        "splits into one decided fact per box (TokenLeafFacts, CostM.gtokenIntervals_run_of_facts); a box's "
        "fact is what `#eval (dweights weights).bind fun dw => gtokenLeaf graph dw task box` prints in a "
        "lean_check module. The worked example below calls it on three boxes of another network of the same "
        "architecture (TokensCost.lean has the operation and its price); state the checker's run for any "
        "environment, as the example's D_run does, or the kernel may evaluate every box at once."
    ),
}


SECOND_EXAMPLE_TEXT = (
    "A second worked example, a scored proof that is not brute force, is in the Lean project at {path} (its "
    "source is not pasted here: read it with read_file). It is a proof of another network, which need not be of "
    "this run's architecture. Take from it how a compact scored proof is put together (what the checker computes "
    "once, the cheap test per input, the lemmas its soundness proof is made of), not its argument."
)


# What templates open_lane_v5 and v6 say about the sessions after the proof rounds (core.open_lane.stages), each only
# when the run has it.
AFTER_HEAD = {0: "This run is about one network.",
              1: "This run is about one network. One thing comes after its rounds, and\nit says what a good proof is:",
              2: "This run is about one network. Two things come after its rounds, and\nthey say what a good proof is:",
              3: "This run is about one network. Three things come after its rounds, and\nthey say what a good proof is:"}
AFTER_CODE_REVIEW = """- {when} the checker of your best scored proof is read: does its count come
  from what it computes on the weights it is given, or from numbers of
  this network written into its code? A checker's own code is not
  charged, so its length means something only in the first case."""
AFTER_SEED_CHECK = """- The seed check. The checker of your best scored proof that can be
  locked, and its soundness proof, are locked and run unchanged on a
  second network: the same architecture and sizes, trained from another
  seed. You then write only the instance for that network, with a new
  certificate if the checker reads one. This measures how a fixed
  checker carries over to another set of weights. One that rests on this
  network's own numbers will certify little there. One that rests on how
  the network computes can still certify less: another seed may compute
  differently, or with smaller margins. Numbers that belong to one
  network reach a checker through the charged certificate, never
  through its code."""
# the same in a run whose checker the service runs compiled (open_lane.instance): there is no instance to write
AFTER_SEED_CHECK_COMPILED = AFTER_SEED_CHECK.replace(
    """seed. You then write only the instance for that network, with a new
  certificate if the checker reads one. This measures how a fixed""",
    """seed. You then give only a new certificate and plan for that network,
  if the checker reads any. This measures how a fixed""")
assert AFTER_SEED_CHECK_COMPILED != AFTER_SEED_CHECK
AFTER_SCALING = """- The scaling question. {when} you are asked how your checker's cost
  grows with the sizes of the network, whether it grows more slowly than
  brute force, and to prove as much of the answer as you can. Nothing
  here asks for a proof at another size. But a checker that reads its
  sizes from the weights, not from numbers written into it, is one this
  question can be asked of."""
MODULES_RULE = """- Keep the checker and the instance in separate modules, from your
  first scored submission on. One or more modules hold `D`, `D_sound`
  and everything they use. A module of its own, which imports them,
  holds `D_instance`, the facts it is built from and the theorem proving
  `Target`. Which module declares a constant and what a module imports
  is read from the compiled modules by Lean, not from their text: the
  modules that declare `D` and `D_sound`, with every module of yours
  they import, are the checker's, and `D_instance` must be declared
  outside them. The checker's modules may import the protected module
  for `graph` and `task`.
"""
MODULES_WHY = {
    "seed_check": """  The seed check locks the first kind and you rewrite the second for the
  other network, where the protected module's name is replaced for you.
  A proof kept in one module cannot be taken there; the receipts below
  say of each scored proof whether it can.
""",
    "scaling": """  The scaling question is asked of the first kind, locked. A proof kept
  in one module cannot be asked it.
""",
    "code_review": """  The reading after the rounds is of the first kind. A proof kept in one
  module is not read.
""",
}


def after_rounds_text(ol: dict) -> str:
    """Part 1's account of what follows the proof rounds: the seed check and the scaling question, as the
    run has them."""
    parts = []
    if ol.get("seed_check"):
        parts.append(AFTER_SEED_CHECK_COMPILED if ol.get("instance") == workflow.COMPILED else AFTER_SEED_CHECK)
    if ol.get("scaling"):
        parts.append(AFTER_SCALING.format(when="Last," if parts and not ol.get("code_review") else "Then"))
    if ol.get("code_review"):
        parts.append(AFTER_CODE_REVIEW.format(when="Last," if parts else "Then"))
    return "\n".join([AFTER_HEAD[len(parts)]] + parts)


def modules_rule_text(ol: dict) -> str:
    """The advice to keep the checker's modules apart from the instance's: only a run with a session after
    its proof rounds needs it, and only one whose proofs have an instance (open_lane.instance kernel)."""
    if ol.get("instance") == workflow.COMPILED:
        return ""
    why = (MODULES_WHY["seed_check"] if ol.get("seed_check") else MODULES_WHY["scaling"] if ol.get("scaling") else
           MODULES_WHY["code_review"] if ol.get("code_review") else None)
    return MODULES_RULE + why if why else ""


# What the template says where an instance is put together from parts (open_lane.split_example): the one trap
# of doing so, and where a complete example is. Nothing here points to a doc: the agent reads none.
SPLIT_TRAP = (
    "  One trap when you do: never leave it to the kernel to see that two\n"
    "  different `CostM.run` terms are equal by unfolding them. It unfolds a\n"
    "  structure projection before anything else, and unfolding this one\n"
    "  runs the whole checker, the evaluation the split avoids. Rewrite with\n"
    "  the definitions' equations instead (`rw [CostM.billed, CostM.exec]`,\n"
    "  and your checker's own definition as a separate `rfl` equation), so\n"
    "  that the terms compared are identical.\n"
)
SPLIT_EXAMPLE_TEXT = SPLIT_TRAP + (
    "  A complete example of an instance put together this way (brute force\n"
    "  on a small network, one decided fact per input and a lemma that glues\n"
    "  them), which read_file reads:\n"
    "  {path}"
)
SPLIT_EXAMPLE_SAME = SPLIT_TRAP + "  The worked example below is put together this way."


def split_example_text(ol: dict) -> str:
    """Where the agent can see an instance put together from small decided facts (open_lane.split_example):
    a file of the Lean project it may read, or the run's own worked example when that is the one."""
    rel = ol.get("split_example")
    if not rel:
        return ""
    return SPLIT_EXAMPLE_SAME if rel == ol.get("example") else SPLIT_EXAMPLE_TEXT.format(path=rel)


def second_example_text(rel: str | None) -> str:
    """Part 1's pointer to open_lane.second_example (prompt template open_lane_v4); empty without one."""
    return SECOND_EXAMPLE_TEXT.format(path=rel) if rel else ""


def extra_sources_text(project: Path, rels: list[str], surface: dict) -> str:
    """What the prompt pastes of the Lean project after the counted language: the files the surface has every
    prompt paste (`pasted`, under the surface's note on them), then the run's own (open_lane.extra_sources)."""
    pasted = [rel for rel in surface.get("pasted") or [] if rel not in rels]
    parts = []
    if pasted:
        note = str(surface.get("pasted_note") or "").strip()
        parts.append((textwrap.fill(note, width=72) + "\n" if note else "") + "\n".join(
            f"From {rel}:\n{lean_block(_read(project, rel, surface))}" for rel in pasted))
    if rels:
        parts.append("\n".join(f"From {rel}:\n{lean_block(_read(project, rel, surface))}" for rel in rels))
    return "\n".join(parts)


def protected_interface(instance: str = workflow.KERNEL) -> str:
    """The protected modules a proof is written against: the claim's and the network's, or, in a run whose
    checker the service runs compiled, the network's alone (nothing is claimed)."""
    if instance == workflow.COMPILED:
        return lean_block(
            "namespace Protected.N_<network>     -- for example Protected.N_max2_v64_s0\n"
            "def graph : Graph := ...            -- the network's graph, operation by operation\n"
            "def weights : Weights ℚ := ...      -- every weight, an exact dyadic rational\n"
            "def task : Task := ...              -- the task: input space and label function\n"
            "end Protected.N_<network>"
        )
    return lean_block(
        "namespace Protected.N_<network>_c<claimed>  -- the claim; for example Protected.N_max2_v64_s0_c4095\n"
        "def graph : Graph := ...            -- the network's graph, operation by operation\n"
        "def weights : Weights ℚ := ...      -- every weight, an exact dyadic rational\n"
        "def task : Task := ...              -- the task: input space and label function\n"
        "def cert : Cert := #[...]           -- the certificate of a scored submission (empty otherwise)\n"
        "def claimedCount : Nat := <claimed>\n"
        "def Target : Prop := claimedCount ≤ numCorrect graph weights task\n"
        "end Protected.N_<network>_c<claimed>\n"
        "\n"
        "namespace Protected.N_<network>             -- the network alone; for example Protected.N_max2_v64_s0\n"
        "def graph : Graph := ...            -- the same three definitions, term for term\n"
        "def weights : Weights ℚ := ...\n"
        "def task : Task := ...\n"
        "end Protected.N_<network>"
    )


def tools_text(surface: dict, ol: dict | None = None, table: dict | None = None) -> str:
    """The tools, how they run, and what two of them reach: the files of the Lean project that the run offers,
    and the libraries of general mathematics it offers whole (open_lane.libraries; core.open_lane.libraries).
    `table` is another inventory than the five (a python_then_lean run's, session.RESEARCH_TOOLS)."""
    libs = libraries.of_run({"open_lane": ol or {}})
    table = libraries.extend_tools(table or Session.TOOLS, libs)  # as the run's sessions have them
    out = "\n".join(f"- {name}: {spec['description']}" for name, spec in table.items())
    out += "\nThe tools answer one call at a time, in the order you make them: a call starts when the one before it has answered."
    if ol and ol.get("python_workspace_mb"):
        out += (f" Your Python workspace (py/) holds up to {ol['python_workspace_mb']:g} MB in "
                f"{ol['python_workspace_files']:,} files.")
    return out + "\n" + surfaces.describe(surface) + ("\n" + libraries.describe(libs) if libs else "")


def protected_interface_real() -> str:
    """The protected module of a network on real inputs, which a proof is written against (its run is always
    compiled: nothing is claimed)."""
    return lean_block(
        "namespace Protected.N_<network>     -- for example Protected.N_rnn2nd_real_tiny_k8_s0\n"
        "def graph : Graph := ...            -- the network's graph, operation by operation; its input gives the numbers\n"
        "def weights : Weights ℚ := ...      -- every weight, an exact dyadic rational, and the table bin_lo, bin_hi\n"
        "def task : RTask := ...             -- the task: its positions, its bins and its label\n"
        "end Protected.N_<network>"
    )


def networks_text_real(entries: list[dict]) -> str:
    """The networks of a run on real inputs: the probability of a right answer, estimated from drawn real inputs, as
    the number of cells it comes to; E; B."""
    lines = []
    for e in entries:
        real, s = e.get("real_correct"), e.get("real_sample") or {}
        acc = ("unknown" if real is None else
               f"right with probability about {100 * e['real_accuracy']:.3f}% ({s.get('inputs', 0):,} real inputs drawn "
               f"from the normal), {real:,} of its {e['n_inputs']:,} cells")
        lines.append(f"- {e['id']} ({e['setting']}): {acc}; E {e['E']:,}; B {e['B']:,}")
    return "\n".join(lines)


def metric_text_real(cfg: dict, entries: list[dict]) -> str:
    """The score of a run on real inputs (cost of finishing, in cells)."""
    if cfg["metric"] != "cost_of_finishing":
        raise PromptError("a run on real inputs is scored on cost of finishing")
    eb = "; ".join(f"{e['id']}: E {e['E']:,}, B {e['B']:,}" for e in entries)
    gamma = float(cfg.get("finishing_gamma", 1.0))  # 1: the text every run before 7 December 2026 was given
    return ("Your score is the cost of finishing. For a checked proof P, the completion cost is\n\n" +
            ("    F(P) = length(P) + c * (correct - certified(P))\n\n" if gamma == 1 else
             "    F(P) = length(P) + gamma * c * (correct - certified(P))\n\n") +
            "with correct the network's probability of answering correctly times the number of cells (an estimate "
            "from drawn real inputs, which no count of cells reaches), certified(P) the number of cells P certifies, "
            "and c the price of one cell in B (B divided by the number of cells). " +
            ("F(P) is what P would cost with every right cell it leaves charged c: a computed figure, not a proof "
             "that was built and checked. " if gamma == 1 else
             f"gamma = {gamma:g} is the weight of each right cell P leaves uncertified: F(P) is what P would cost with "
             "every right cell it leaves charged gamma * c, a computed figure, not a proof that was built and "
             "checked. Below 1, a shorter proof that certifies less can beat a longer one that certifies more. ") +
            "The score is B divided by the smallest F over the checked proofs, so it is never below 1. A submission "
            "improves the score when it lowers the best completion cost found so far. With this many cells, the "
            "score follows the share of the probability a proof certifies far more than its length. There are no "
            f"budgets to aim at.\nE (reading the weights, the table of cut points included) and B (the cell-by-cell "
            f"price: every cell at c): {eb}.")


def networks_text(entries: list[dict]) -> str:
    lines = []
    for e in entries:
        real = e.get("real_correct")
        acc = f"{real:,} of {e['n_inputs']:,} ({100 * real / e['n_inputs']:.3f}%)" if real is not None else "unknown"
        lines.append(f"- {e['id']} ({e['setting']}): correct {acc}; E {e['E']:,}; B {e['B']:,}")
    return "\n".join(lines)


def budgets_text(ol: dict) -> str:
    """A session's budgets, as the prompt's {BUDGETS} says them."""
    budgets = (f"{ol['compile_calls']} lean_check calls, {ol['python_calls']} run_python calls, "
               f"{ol['submissions']} submissions, {ol['worker_seconds']:,} s of wall clock")
    if ol.get("notes_reserve_seconds"):
        budgets += (f", of which the last {ol['notes_reserve_seconds']:,} s are kept for your answer. Every tool's answer says "
                    "how many seconds are left before them (`remaining.seconds`); no call runs past that (a compile, a "
                    "program or a submission still running is stopped), and when none are left the tools refuse")
    if ol.get("compile_seconds"):
        budgets += (f". One lean_check is stopped after {int(ol['compile_seconds']):,} s unless the call asks for more "
                    "with max_seconds (at most 3,600)")
    return budgets


LABEL_POINTER = ("Which output is correct is defined by the label function of the protected module's task "
                 "(`task.label`).")


def task_text(ol: dict, folder: ModelFolder) -> str:
    """What the prompt says of the task in words: the model folder's account of the inputs and of how the output is
    read (open_lane.task_text), then where the label is defined. Never which output is correct: the agent is not
    told what a network does (docs/decisions/agent-told-nothing.md), so a text that names the folder's own label
    is refused."""
    said = " ".join(str(ol.get("task_text") or "").split())
    label = getattr(folder.task, "GROUP_LABEL", None)
    if isinstance(label, str) and label and label.lower() in said.lower():
        raise PromptError(f"open_lane.task_text says what the correct output is ({label!r}): it may describe the "
                          "inputs and how the output is read, and nothing else")
    return (said + " " if said else "") + LABEL_POINTER


def static_values(cfg: dict, folder: ModelFolder, entries: list[dict]) -> dict:
    project = lean_project(cfg)
    surface = surfaces.of_run(cfg)
    settings = list(dict.fromkeys(e["setting"] for e in entries))
    units = WORDS[is_real(cfg)]["units"]  # what a size setting has so many of: inputs, or cells on real inputs
    size_settings = "; ".join(
        f"{s}: " + ", ".join(f"{k}={v}" for k, v in folder.sizes(s).items()) + f" ({folder.n_inputs(s):,} {units})" for s in settings
    )
    ol = cfg["open_lane"]
    budgets = budgets_text(ol)
    compiled = workflow.is_compiled(cfg)
    return {
        "MODEL_SOURCE": "\n```python\n" + folder.source().rstrip() + "\n```",
        "TASK_DESCRIPTION": task_text(ol, folder),
        "SIZE_SETTINGS": size_settings,
        "NETWORKS": networks_text_real(entries) if is_real(cfg) else networks_text(entries),
        "PROTECTED_INTERFACE": protected_interface_real() if is_real(cfg) else protected_interface(workflow.instance(cfg)),
        "SPEC": ("\n".join(lean_block(_read(project, rel, surface)) for rel in REAL_SPEC) if is_real(cfg) else
                 lean_block(_read(project, "CompactCheck/Spec.lean", surface))),
        "COUNTED": lean_block(_read(project, "CompactCheck/Counted.lean", surface)),
        "COUNTED_OPS": lean_block(_read(project, "CompactCheck/CountedOps.lean", surface)),
        "EXAMPLE": lean_block(elide_repeats(_read(project, ol["example"], surface))),
        "EXTRA_SOURCES": extra_sources_text(project, ol["extra_sources"], surface),
        "SECOND_EXAMPLE": second_example_text(ol.get("second_example")),
        "SPLIT_EXAMPLE": "" if compiled else split_example_text(ol),
        "MODEL_NOTES": (ol.get("notes") or "").strip(),
        "AFTER_ROUNDS": after_rounds_text(ol),
        "MODULES_RULE": modules_rule_text(ol),
        "KNOWLEDGE": KNOWLEDGE_TEXT[ol.get("knowledge", "minimal")],
        "TOOLS": tools_text(surface, cfg["open_lane"], tool_table(False, compiled)),
        "BUDGETS": budgets,
        "METRIC": (metric_text_real(cfg, entries) if is_real(cfg) else metric_text(cfg, folder, entries)) + (
            f"\nThe budget grid, per size setting: {grid_text(entries, cfg['budget_ratio'])}." if cfg["metric"] == "Q_grid" else ""),
        **phase_static_values(cfg, surface),
    }


def phase_static_values(cfg: dict, surface: dict) -> dict:
    """What the phase templates of a python_then_lean run say in part 1 (core.open_lane.workflow); nothing for
    another run, whose templates do not ask for it."""
    if not workflow.is_phased(cfg):
        return {}
    sched = workflow.schedule(cfg)
    (d0, d1), (f0, f1) = sched["discovery_rounds"], sched["formalization_rounds"]
    probe, res = sched["probe"], sched["research"]
    allowance = (f"{probe['compile_calls']} lean_check compiles, {probe['auxiliary_submissions']} auxiliary submissions and "
                 f"{probe['seconds']:,.0f} s of their wall clock (the service's work and Lean's questions included)")
    if not (probe["compile_calls"] or probe["auxiliary_submissions"]) or not probe["seconds"]:
        allowance = "none: this run's discovery phase uses no Lean"
    return {
        "PHASE_SCHEDULE": (f"This run has two phases on a fixed schedule. Rounds {d0} to {d1} are discovery: Python "
                           "experiments and mathematical arguments, written to the research folder, with a small Lean "
                           f"allowance. Rounds {f0} to {f1} are formalization: the strongest saved candidates are turned into "
                           "accepted Lean results. Neither phase ends early for want of a submission."),
        "PROBE_ALLOWANCE": allowance,
        "RESEARCH_LIMITS": f"The folder holds up to {res['mb']:g} MB in {res['files']:,} files.",
        "RESEARCH_TOOLS": tools_text(surface, cfg["open_lane"], tool_table(True, workflow.is_compiled(cfg))),
    }


# part 2 ------------------------------------------------------------------------------------
# What a run on real inputs pastes as the specification (the templates' {SPEC}): what "correct" means on real
# numbers, and the probability and what a count of cells claims.
REAL_SPEC = ("CompactCheck/CorrectReal.lean", "CompactCheck/SpecReal.lean")


def is_real(cfg: dict) -> bool:
    """Whether the run is about a network on real inputs (open_lane.inputs, the model folder's): its proofs count
    cells and bound a probability (the Lean service's docs/REAL_INPUTS.md)."""
    return (cfg.get("open_lane") or {}).get("inputs") == "real"


# How the scoreboard and the receipts name what a proof counts and what finishing costs: inputs and brute force
# on tokens; on real inputs cells, and the cell-by-cell price (every cell at what the Lean service's rule for
# one cell charges; a price and no supplied proof, since runs are not given that rule).
WORDS = {False: {"brute": "brute force", "units": "inputs", "unit": "input", "right": "correct inputs",
                 "rest": "inputs by brute force"},
         True: {"brute": "the cell-by-cell price", "units": "cells", "unit": "cell",
                "right": "right cells (estimated)", "rest": "cells at the cell-by-cell price"}}


def _num(x: float) -> str:
    return f"{x:,.0f}" if float(x).is_integer() else f"{x:,.1f}"


def finishing_scoreboard(records: list[dict], entries: list[dict], budget_ratio, real: bool = False) -> str:
    """The scoreboard of a run scored on cost of finishing: the one score, then per network the cheapest way
    to finish from the checked proofs (the proof used, and what is left to brute force). No other metric is
    shown: the agent is asked to raise this number and nothing else."""
    summary = summarize(records, entries, budget_ratio)
    if not summary:
        return "nothing checked yet"
    w = WORDS[real]
    fr = frontier(records)
    by_id = {e["id"]: e for e in entries}
    n = sum(len(v["networks"]) for v in summary.values())
    if n == 1:
        lines = [f"Score: {run_cost_of_finishing(summary):.3f} (cost of finishing; {w['brute']} is 1.000)"]
    else:
        lines = [f"Score: {run_cost_of_finishing(summary):.3f} (cost of finishing, the geometric mean over the {n} "
                 f"networks of the run; {w['brute']} everywhere is 1.000)"]
    for setting, v in summary.items():
        if n != 1:
            lines.append(f"{setting}: geometric mean {v['cost_of_finishing_geomean']:.3f}")
        for nid in v["networks"]:
            e = by_id[nid]
            d = finishing_detail(fr.get(nid, []), e, records)
            if d is None:
                lines.append(f"  {nid}: 1.000. No proof yet: finishing is {w['brute']}, B = {e['B']:,}.")
            elif d["total"] >= e["B"]:
                lines.append(f"  {nid}: 1.000. No proof beats {w['brute']} yet (B = {e['B']:,}; " +
                             (f"one {w['unit']} by {'that price' if real else 'brute force'} costs {_num(d['per_input'])})."
                              if gamma_of(e) == 1 else
                              f"each {w['unit']} a proof leaves uncertified is charged {_num(d['per_input'])}, gamma "
                              f"{gamma_of(e):g} times what {w['brute']} charges for one)."))
            elif d["uncovered"] == 0:
                lines.append(f"  {nid}: {d['ratio']:.3f}. Cheapest complete proof: length {d['length']:,}, certifying all "
                             f"{e['real_correct']:,} {w['right']} (B = {e['B']:,}).")
            else:
                rest = (f"{w['rest']} at {_num(d['per_input'])} each" if gamma_of(e) == 1 else
                        f"{w['units']} left uncertified at gamma * c = {_num(d['per_input'])} each")
                lines.append(f"  {nid}: {d['ratio']:.3f}. Cheapest way to finish: {_num(d['total'])} = a proof of length "
                             f"{d['length']:,} certifying {d['certified']:,} of the {e['real_correct']:,} {w['right']}, plus "
                             f"{d['uncovered']:,} {rest} (B = {e['B']:,}).")
    return "\n".join(lines)


def scoreboard(records: list[dict], entries: list[dict], budget_ratio, metric: str | None = None, real: bool = False) -> str:
    if metric == "cost_of_finishing":
        return finishing_scoreboard(records, entries, budget_ratio, real)
    lines = []
    for setting, s in summarize(records, entries, budget_ratio).items():
        lines.append(f"{setting}: Q_above mean {s['Q_above_mean']:.4f}, worst {s['Q_above_worst']:.4f}; "
                     f"Q_exact mean {s['Q_exact_mean']:.4f}; Q median {s['Q_median']:.4f}; "
                     f"cost of finishing median {s['cost_of_finishing_median']:.2f}")
        for nid, m in s["networks"].items():
            full = f"{m['shortest_full']:,} (B/{m['B'] / m['shortest_full']:.1f})" if m["shortest_full"] else "none"
            line = m["brute_force_line"]
            lines.append(f"  {nid}: Q_above {m['Q_above']:.4f}, Q_exact {m['Q_exact']:.4f}, Q {m['Q']:.4f}; best certified accuracy "
                         f"{100 * m['best_accuracy']:.3f}% of {100 * (m['real_accuracy'] or 0):.3f}%{sampled_note(m.get('real_sample'))}; shortest full-accuracy proof "
                         f"{full}; {m['points']} frontier proofs, {m['points_above_line']} above the brute-force line "
                         f"(k inputs for {line['c']:g} k + {line['E']:g}, up to {line['coverage']})")
    return "\n".join(lines) if lines else "nothing checked yet"


def lock_readiness(run: RunDir, records: list[dict], project: Path, unread: list | None = None) -> dict:
    """For a run with a seed check: per scored open-lane proof, None if its checker can be locked and taken
    to the second network, else the reason it cannot (core.open_lane.lock: Lean is asked what the modules
    the service compiled declare). A proof Lean could not be asked about is left out, since nothing is known
    about it, and named in `unread` for the log."""
    from .lock import LockUnread, lockable

    out = {}
    for r in records:
        if r.get("lane") == "open" and r.get("status") == "ok" and not r.get("stage"):
            d = run.round_path(r["round"]) / f"attempt_{r['attempt']}" / "open_lane" / "submissions" / f"{int(r.get('submission') or 0):03d}"
            try:
                out[r["record_id"]] = lockable(d, project)
            except LockUnread as exc:
                if unread is not None:
                    unread.append(f"{r['record_id']}: {exc}")
    return out


def receipts_text(records: list[dict], entries: list[dict] | None = None, metric: str | None = None,
                  ready: dict | None = None, real: bool = False) -> str:
    """The agent's submissions so far, one line each. A scored proof's line says what it is worth under the
    run's metric: under cost of finishing, what finishing from it costs against brute force; otherwise,
    whether it lies above the brute-force line. In a run with a seed check (`ready`, lock_readiness) it
    also says whether the proof can be taken there."""
    lines = []
    finishing = metric == "cost_of_finishing"
    by_id = {e["id"]: e for e in entries or []}
    lines_by_net = {} if finishing else {e["id"]: brute_force_line(e, records) for e in entries or []}
    for r in records:
        if r.get("lane") != "open" or r.get("status") == "no_submission":
            continue
        claimed = "" if r.get("claimed_count") is None else f", claimed {r.get('claimed_count')}"  # none: the service ran it
        head = f"- round {r['round']} submission {r.get('submission')}: {r.get('network')}{claimed}: {r['status']}"
        if r["status"] == "ok":
            line = lines_by_net.get(r.get("network"))
            above = ""
            e = by_id.get(r.get("network"))
            if finishing and e is not None:
                d = finishing_detail([{"length": r["length"], "certified": r["certified"], "n_inputs": e["n_inputs"]}], e, records)
                if d is not None:
                    brute = WORDS[real]["brute"]
                    above = (f"; finishing from it costs {_num(d['total'])}, against {e['B']:,} for {brute} (a ratio of {d['ratio']:.3f})"
                             if d["total"] < e["B"] else
                             f"; finishing from it costs {_num(d['total'])}, no less than {brute} ({e['B']:,}): it adds nothing to the score")
            elif line is not None:
                k = line_certified(line, r["length"])
                above = (f"; above the brute-force line (which certifies {k} at this length)" if r["certified"] > k
                         else f"; not above the brute-force line (which certifies {k} at this length): scores nothing")
            if ready is not None and r.get("record_id") in ready:
                why = ready[r["record_id"]]
                above += "; ready for the seed check" if why is None else f"; not ready for the seed check: {why[:MAX_REASON]}"
            lines.append(f"{head}, certified {r['certified']}, length {r['length']:,} (bill {r['length_by_rule']['bill']:,}){above}")
        elif r["status"] == "lemma":
            beyond = f"; {r['error'][:MAX_REASON]}" if r.get("error") else ""  # it uses what the run does not offer
            lines.append(f"{head} (auxiliary lemma accepted): {(r.get('statement') or '')[:MAX_REASON]}{beyond}")
        elif r["status"] == "verified":
            lines.append(f"{head}, certified {r['certified']}; {(r.get('error') or '')[:MAX_REASON]}")
        else:
            lines.append(f"{head}: {(r.get('error') or '')[:MAX_REASON]}")
    return "\n".join(lines) if lines else "none yet"


def earlier_receipts(run: RunDir, cfg: dict, entries: list[dict]) -> str:
    """In a run that continues an earlier one (core.open_lane.continuation): that run's submissions, listed apart
    and never counted here, with whether the same acceptance service answered them, and what the person running
    the continuation noted about them (open_lane.continue_note). Empty for any other run."""
    bases = continuation.roots(run.path)
    if not bases:
        return ""
    here = (read_json(run.path / "versions.json") if (run.path / "versions.json").is_file() else {}).get("lean_checker") or {}
    parts = []
    for i, base in enumerate(reversed(bases)):
        then = continuation.lean_checker_of(base) or {}
        same = bool(then) and all(then.get(x) == here.get(x) for x in ("commit", "policy"))
        service = ("the acceptance service that answered them is this run's" if same else
                   "another version of the acceptance service answered them, and this run's may answer the same "
                   "submission differently")
        records = [r for r in continuation.records_of(base) if not r.get("stage")]
        parts.append(f"{'Before this run' if i == 0 else 'Before that'}, in the earlier run {continuation.run_id_of(base)}, "
                     f"whose work this run goes on with ({service}; they count there, not here):\n"
                     + receipts_text(records, entries, cfg["metric"], None, is_real(cfg)))
    note = str((cfg.get("open_lane") or {}).get("continue_note") or "").strip()
    return "\n\n".join(parts + ([note] if note else []))


def accepted_sources(run: RunDir, records: list[dict], n: int, max_chars: int) -> str:
    accepted = [r for r in records if r.get("lane") == "open" and r["status"] in ("ok", "verified", "lemma")]
    accepted.sort(key=lambda r: (r["round"], r["attempt"], r.get("submission") or 0), reverse=True)
    parts, used = [], 0
    for r in accepted[:n]:
        d = run.round_path(r["round"]) / f"attempt_{r['attempt']}" / "open_lane" / "submissions" / f"{r.get('submission', 0):03d}"
        for p in sorted(d.glob("Candidate/**/*.lean")):
            text = p.read_text()
            if used + len(text) > max_chars:
                text = text[: max(0, max_chars - used)] + "\n-- (cut)"
            used += len(text)
            parts.append(f"round {r['round']}, {r.get('network')}, {r['status']}, {p.relative_to(d)}:\n{lean_block(text)}")
            if used >= max_chars:
                break
        if used >= max_chars:
            break
    return "\n\n".join(parts) if parts else "none yet"


WORKSPACE_HEAD = (
    "These modules, from the submissions the service accepted in earlier rounds (the latest accepted version of "
    "each), are in your workspace and were compiled there before this session began. Import them (`import "
    "Candidate.<Name>`) rather than pasting their code again; read one with read_file (path Candidate/<Name>.lean); "
    "submit_candidate adds the workspace modules your submitted modules import, and the service checks them "
    "afresh with every submission. Saving a module of the same path with lean_check replaces it."
)


DRAFTS_HEAD = (
    "Your unfinished work, as your last session left it: these modules were in your workspace when it ended, and no "
    "submission the service accepted has them as they are. They are drafts, not accepted: nothing in them counts "
    "until a submission of them is accepted. None was compiled before this session began: compile one with "
    "lean_check (`edits: []` compiles it as saved) before another module imports it. A draft whose path an accepted "
    "module holds is set apart in drafts/: read it there, and save it at a path with lean_check to go on with it."
)
# the modules a fresh run was given to start from (open_lane.start_drafts), for as long as the agent leaves them as they are
GIVEN_HEAD = (
    "Modules this run was given to start from. They are in your workspace and are yours to use, change or leave. "
    "They are drafts, not accepted: nothing in them counts until a submission of them is accepted in this run. None "
    "was compiled before this session began: compile one with lean_check (`edits: []` compiles it as saved) before "
    "another module imports it."
)
MAX_DRAFTS_LISTED = 40
PYTHON_HEAD = (
    "Your Python workspace (py/), as your last session left it: the files your run_python code kept there. Your "
    "code finds them at py/<name> (`import name` loads py/name.py), and read_file reads the text ones. Nothing in "
    "Python is checked or counted: what you found there counts once a proof of it is accepted."
)


def saved_text(saved_round, from_run) -> str | None:
    """When a draft or a Python file was last saved: a round of this run or of the earlier run it continues."""
    if saved_round and from_run:
        return f"last saved in round {saved_round} of the earlier run {from_run}"
    if saved_round:
        return f"last saved in round {saved_round}"
    return f"from the earlier run {from_run}" if from_run else None


def draft_line(d: dict) -> str:
    """One draft, for part 2: where it is, its size, when it was last saved and whether it compiled then."""
    where = f"drafts/{d['path']}" if d.get("set_apart") else d["path"]
    facts = [f"{d.get('lines')} lines"]
    when = saved_text(d.get("saved_round"), d.get("from_run"))
    if when:
        facts.append(when)
    compiled = d.get("compiled")
    if compiled is True:
        facts.append("it compiled then")
    elif compiled is False:
        facts.append("its compile was stopped then" if d.get("stopped") else "it did not compile then")
    if d.get("set_apart"):
        facts.append(f"the accepted {d['path']} holds its path")
    return f"- {where} ({'; '.join(facts)})"


def python_line(path: str, f: dict) -> str:
    when = saved_text(f.get("saved_round"), f.get("from_run")) or "carried from an earlier round"
    return f"- py/{path} ({f.get('bytes', 0):,} bytes, {when})"


def workspace_text(carried, drafts=None, python=None, real: bool = False) -> str:
    """Part 2's account of the modules carried into this round's workspace, of the agent's drafts and of its
    Python workspace (core.open_lane.session): the accepted ones first, the drafts apart, then the Python files.
    A proof's count is of inputs, or of cells on real inputs."""
    units = WORDS[real]["units"]
    parts = []
    if carried and isinstance(carried, list):
        lines = [WORKSPACE_HEAD]
        for m in carried:
            if m.get("beyond_offered"):
                what = "accepted, not counted: it uses what this run does not offer"
            elif m.get("kind") == "auxiliary":
                what = f"accepted lemma {m.get('theorem')}"
            elif m.get("scored"):
                of = f"wrong {units}" if m.get("claim") == "wrong" else units  # which inputs the proof counts
                what = f"scored proof ({m.get('certified')} {of}, length {m.get('length'):,})" if m.get("length") else "scored proof"
            else:
                what = f"verified proof ({m.get('certified')} {'wrong ' + units if m.get('claim') == 'wrong' else units})"
            state = "compiled" if m.get("compiled") else "did not compile here: " + " | ".join(m.get("errors") or [])[:MAX_REASON]
            where = f"round {m['round']}" + (f" of the earlier run {m['from_run']}" if m.get("from_run") else "")
            lines.append(f"- {m['path']} ({m.get('lines')} lines; {where}, submission {m['submission']}, {what}): {state}")
            if isinstance(m.get("replaced"), dict):
                # the person running the run adapted it to the Lean library as it is now (open_lane.carried_replace)
                note = str(m["replaced"].get("note") or "").strip()
                lines.append("  The workspace holds a version of it adapted to the Lean library as it is now, not the "
                             "accepted text" + (f": {note}" if note else "."))
        parts.append("\n".join(lines))
    given = [d for d in drafts if d.get("given")] if isinstance(drafts, list) else []
    if given:
        lines = [GIVEN_HEAD]
        for d in sorted(given, key=lambda d: d["path"]):
            note = str(d.get("note") or "").strip()
            lines.append(f"- {d['path']} ({d.get('lines')} lines)" + (f": {note}" if note else ""))
        parts.append("\n".join(lines))
        drafts = [d for d in drafts if not d.get("given")]
    if drafts and isinstance(drafts, list):
        ds = sorted(drafts, key=lambda d: (bool(d.get("from_run")), -(d.get("saved_round") or 0), d["path"]))  # this run's first
        lines = [DRAFTS_HEAD] + [draft_line(d) for d in ds[:MAX_DRAFTS_LISTED]]
        if len(ds) > MAX_DRAFTS_LISTED:
            rest = ds[MAX_DRAFTS_LISTED:]
            lines.append(f"- and {len(rest)} more, saved earlier: " + ", ".join(
                (f"drafts/{d['path']}" if d.get("set_apart") else d["path"]) for d in rest))
        parts.append("\n".join(lines))
    if python and isinstance(python, dict):
        files = sorted(python.items(), key=lambda kv: (bool(kv[1].get("from_run")), -(kv[1].get("saved_round") or 0), kv[0]))
        lines = [PYTHON_HEAD] + [python_line(p, f) for p, f in files[:MAX_DRAFTS_LISTED]]
        if len(files) > MAX_DRAFTS_LISTED:
            lines.append(f"- and {len(files) - MAX_DRAFTS_LISTED} more, saved earlier: "
                         + ", ".join(f"py/{p}" for p, _ in files[MAX_DRAFTS_LISTED:]))
        parts.append("\n".join(lines))
    return "\n\n".join(parts) if parts else "none yet"


# What a session's response is when it ended without the agent's answer (core.open_lane.backends): no notes.
NO_ANSWER = re.compile(r"^\(the session (ran out of time|reached its turn limit)\)$")


def latest_notes(run: RunDir, k: int, max_chars: int, heading: str | None = None) -> str:
    """The notes of the latest round whose sessions left any: of this run's rounds before k, then, in a run that
    continues an earlier one (core.open_lane.continuation), of that run's proof rounds, named as the earlier
    run's. A round whose sessions ended without the agent's answer (out of time) is named, so the agent knows
    these notes are older than its last round. With `heading` (a free run's CLAIM), an answer is taken from that
    heading on, heading included, where it has one."""
    sources = [(run.path, list(range(k - 1, 0, -1)), None)]
    sources += [(base, sorted(continuation.rounds_of(base), reverse=True), continuation.run_id_of(base))
                for base in reversed(continuation.roots(run.path))]
    without: list[tuple[int, str | None]] = []
    for base, rounds, from_run in sources:
        for kk in rounds:
            rdir = Path(base) / f"round_{kk:03d}"
            j = 0
            texts = []
            while (rdir / f"attempt_{j}").is_dir():
                f = rdir / f"attempt_{j}" / "response.md"
                t = f.read_text() if f.is_file() else None
                if t:
                    m = re.search(rf"^({re.escape(heading)}:.*)\Z", t, re.S | re.M) if heading else None
                    m = m or re.search(r"NOTES:(.*)\Z", t, re.S)
                    if m or not (NO_ANSWER.match(t.strip()) or _stopped_on_budget(rdir / f"attempt_{j}")):
                        texts.append((m.group(1) if m else t).strip())
                j += 1
            if texts:
                out = "\n".join(texts)
                out = out[:max_chars] + ("\n(cut)" if len(out) > max_chars else "")
                head = _without_notes(without) + " " if without else ""
                if without or from_run:
                    head += f"These are the notes of round {kk}" + (f" of the earlier run {from_run}" if from_run else "") + ".\n"
                return head + out
            if j:
                without.append((kk, from_run))
    return _without_notes(without) if without else "none yet"


def _stopped_on_budget(attempt: Path) -> bool:
    """A session its spending cap stopped (core/open_lane/backends.py): its response is what it had said so far,
    not its answer, so it left no notes."""
    try:
        return (json.loads((attempt / "response_meta.json").read_text()) or {}).get("stop_reason") == "budget"
    except (OSError, ValueError, AttributeError):
        return False


def _without_notes(rounds: list[tuple[int, str | None]]) -> str:
    named = ", ".join(f"{kk}" + (f" of the earlier run {r}" if r else "") for kk, r in rounds[::-1])
    return (f"Round{'s' if len(rounds) > 1 else ''} {named} ended without notes: the session ended before your answer. "
            "Its unfinished modules are in your workspace.")


def stalled(records: list[dict], k: int, n: int) -> bool:
    """No accepted open-lane submission in agent rounds k-n to k-1 (and there were that many rounds)."""
    if k - 1 < n:
        return False
    recent = [r for r in records if r.get("lane") == "open" and k - n <= r["round"] <= k - 1]
    return not any(r["status"] in ("ok", "verified", "lemma") for r in recent)


def aim(records: list[dict], entries: list[dict], cfg: dict, k: int, stall: bool = True) -> str:
    summary = summarize(records, entries, cfg.get("budget_ratio"))
    if cfg["metric"] == "cost_of_finishing":
        ratios = [finishing_ratio(m["cost_of_finishing"]) for v in summary.values() for m in v["networks"].values()]
        if len(ratios) == 1:  # one network: no talk of a mean, or of a checker for several networks
            text = AIM_TEXT.format(scores=f"cost_of_finishing: {run_cost_of_finishing(summary):.3f}")
        else:
            text = AIM_FINISHING_TEXT.format(scores=f"cost_of_finishing: {run_cost_of_finishing(summary):.3f}, the geometric mean "
                                                    f"over the run's {len(ratios)} networks")
        at_one = sum(1 for x in ratios if x <= 1.0)
        if at_one and len(ratios) > 1:
            text += "\n" + AIM_UNCOVERED_TEXT.format(n=at_one, total=len(ratios))
    else:
        text = AIM_TEXT.format(scores=f"{cfg['metric']}: " + metric_scores(summary, cfg["metric"]))
    if stall and stalled(records, k, cfg["open_lane"]["stall_rounds"]):
        text += "\n" + STALL_TEXT.format(n=cfg["open_lane"]["stall_rounds"])
    if is_real(cfg):  # a proof on real inputs counts cells, and what finishing costs is the cell-by-cell price
        for old, new in AIM_REAL:
            text = text.replace(old, new)
    return text


# part 2 of a python_then_lean run's phases (core.open_lane.workflow) ---------------------------------
SHORTLIST_ASK = ('This is the last discovery round. Before you end, write Research/shortlist.json: the candidates to '
                 'formalise, in order of priority, each with the reason for its place, as a JSON list '
                 '[{"id": "c001", "reason": "..."}, ...]. The formalization sessions start from it.')


def phase_now(cfg: dict, k: int) -> str:
    sched = workflow.schedule(cfg)
    (d0, d1), (f0, f1) = sched["discovery_rounds"], sched["formalization_rounds"]
    if workflow.phase(cfg, k) == workflow.DISCOVERY:
        text = (f"Round {k}: discovery round {k - d0 + 1} of {d1 - d0 + 1}. Formalization runs from round {f0} to round {f1}.")
        return text + ("\n" + SHORTLIST_ASK if k == d1 else "")
    return f"Round {k}: formalization round {k - f0 + 1} of {f1 - f0 + 1}, the last proof round being {f1}."


def _num_or(x) -> str:
    return "none" if x is None else (f"{x:,}" if isinstance(x, int) and not isinstance(x, bool) else str(x)[:60])


def candidate_line(c: dict) -> str:
    est = (f"estimated coverage {_num_or(c.get('estimated_coverage'))}, estimated cost {_num_or(c.get('estimated_cost'))}"
           + (f" ({str(c.get('cost_estimation_method'))[:120]})" if c.get("cost_estimation_method") else ""))
    bad = f" [record: {'; '.join(c['problems'])}]" if c.get("problems") else ""
    return (f"- {c['id']}: {str(c.get('title') or '(no title)')[:120]}; your assessment: "
            f"{str(c.get('agent_assessment') or 'none')[:40]}; {est}{bad}")


def research_text(run_dir: Path, max_files: int = 40) -> str:
    cands = research.candidates(run_dir)
    files = research.listing(run_dir)
    if not cands and not files:
        return "The research folder is empty."
    lines = ["Candidates:" if cands else "No candidate records yet."]
    lines += [candidate_line(c) for c in cands]
    total, count = research.usage(run_dir)
    lines.append(f"Files ({count}, {total:,} bytes; read them with read_file):")
    newest = sorted(files, key=lambda f: (bool(f.get("from_run")), -(f.get("round") or 0), f["path"]))[:max_files]

    def when(f: dict) -> str:
        if f.get("from_run"):
            return (f", round {f['round']}" if f.get("round") else "") + f" of the earlier run {f['from_run']}"
        return f", round {f['round']}" if f.get("round") else ""

    lines += [f"- {f['path']} ({f['bytes']:,} bytes{when(f)})" for f in sorted(newest, key=lambda f: f["path"])]
    if len(files) > max_files:
        lines.append(f"... and {len(files) - max_files} more (research_list lists them all)")
    return "\n".join(lines)


def probes_text(run_dir: Path) -> str:
    left = workflow.probe_left(run_dir)
    lines = [f"Left of the allowance: {left['compile_calls']} compiles, {left['auxiliary_submissions']} auxiliary submissions, "
             f"{left['seconds']:,.0f} s."]
    entries = workflow.probe_entries(run_dir)
    if not entries:
        lines.append("No Lean check yet. None is required.")
    for e in entries:
        lines.append(f"- round {e.get('round')}, {e['kind']} for {e.get('candidate_id')}: "
                     f"{e.get('outcome') or 'did not finish (its share counts whole)'}; question: {str(e.get('question') or '')[:200]}")
    return "\n".join(lines)


def shortlist_text(run_dir: Path) -> str:
    """The transition's record: the shortlist and the candidates as discovery left them (a read-only copy)."""
    tr = workflow.transition(run_dir)
    if tr is None:
        return "(the transition has not been recorded)"
    base = Path(run_dir) / tr["snapshot"]
    cands = {c["id"]: c for c in research.candidates(run_dir, base)}
    if tr["ranked"]:
        lines = ["In the order discovery ranked them (a copy of the folder as discovery left it is kept; the folder "
                 "itself is yours to change):"]
        for i, x in enumerate(tr["shortlist"], 1):
            c = cands.get(x["id"])
            lines.append(f"{i}. {x['id']}: {x['reason'][:400]}")
            if c is None:
                lines.append("   (no record of this candidate was saved)")
            else:
                lines.append("   " + candidate_line(c)[2:])
                if c.get("mechanism_claim"):
                    lines.append(f"   mechanism: {str(c['mechanism_claim'])[:500]}")
        rest = [c for i, c in cands.items() if i not in {x['id'] for x in tr['shortlist']}]
        if rest:
            lines.append("Saved but not shortlisted:")
            lines += [candidate_line(c) for c in rest]
        return "\n".join(lines)
    if not cands:
        return ("Discovery left no shortlist and no candidate record. Read Research/ (research_list) and the latest notes, "
                "and choose what to formalise.")
    return "\n".join(["Discovery left no shortlist. The saved candidates, unranked: choose among them."]
                     + [candidate_line(c) for c in cands.values()])


def phase_values(cfg: dict, run: RunDir, records: list[dict], entries: list[dict], k: int, session, nudge: str) -> dict:
    values = {"PHASE_NOW": phase_now(cfg, k), "SCOREBOARD": scoreboard(records, entries, cfg.get("budget_ratio"), cfg["metric"], is_real(cfg)),
              "RECEIPTS": receipts_text(records, entries, cfg["metric"], None, is_real(cfg)),
              "RESEARCH": research_text(run.path),
              "WORKSPACE": workspace_text(session.state.get("carried"), session.state.get("drafts"), session.state.get("py_files"), is_real(cfg))}
    if workflow.phase(cfg, k) == workflow.DISCOVERY:
        values["PROBES"] = probes_text(run.path)
    else:
        values["SHORTLIST"] = shortlist_text(run.path)
        values["AIM"] = aim(records, entries, cfg, k, stall=False) + ("\n" + nudge if nudge else "")
    return values


def build_open_lane_prompt(cfg: dict, folder: ModelFolder, entries: list[dict], run: RunDir, k: int) -> Prompt:
    template = workflow.template(cfg, k)  # the phase's in a python_then_lean run, prompt_template otherwise
    phase = workflow.phase(cfg, k)
    if phase == workflow.FREE:  # a free run's rounds have their own prompt (core.open_lane.free_prompt)
        from . import free_prompt

        return free_prompt.build(cfg, folder, entries, run, k)
    part1_t, part2_t = load_template(template)
    terms = forbidden(folder)
    part1 = fill(part1_t, static_values(cfg, folder, entries))
    leaked = [t for t in terms if t in part1]
    if leaked:
        raise PromptError(f"the model folder puts forbidden strings into the prompt: {leaked}")
    records = [r for r in run.read_archive() if r["round"] < k]
    budget = cfg["prompt_budget_tokens"] * CHARS_PER_TOKEN
    lemma_chars, notes_chars = MAX_LEMMA_CHARS, MAX_NOTES_CHARS
    trimmed = []
    # the round's first session, made now so that the prompt can say what was carried into its workspace and
    # whether it compiled; the backend opens the same session (Session.create returns an existing one)
    try:
        session = Session.create(run.round_path(k) / "attempt_0" / "open_lane", cfg, cfg["model"], entries, run.path)
    except ToolError as exc:  # a carried module's replacement that fits no carried module (open_lane.carried_replace)
        raise PromptError(f"the round's session cannot be made: {exc}") from exc
    unread: list[str] = []
    ready = (lock_readiness(run, records, lean_project(cfg), unread)
             if cfg["open_lane"].get("seed_check") and phase != workflow.DISCOVERY else None)
    nudge = not_ready_line(records, entries, ready, workflow.is_compiled(cfg))
    earlier = earlier_receipts(run, cfg, entries)  # a continuation's earlier run, listed apart
    if phase:
        values = phase_values(cfg, run, records, entries, k, session, nudge)
        values["RECEIPTS"] = receipts_text(records, entries, cfg["metric"], ready, is_real(cfg)) + (f"\n\n{earlier}" if earlier else "")
    else:
        values = {
            "SCOREBOARD": scoreboard(records, entries, cfg.get("budget_ratio"), cfg["metric"], is_real(cfg)),
            "RECEIPTS": receipts_text(records, entries, cfg["metric"], ready, is_real(cfg)) + (f"\n\n{earlier}" if earlier else ""),
            "AIM": aim(records, entries, cfg, k) + ("\n" + nudge if nudge else ""),
            "WORKSPACE": workspace_text(session.state.get("carried"), session.state.get("drafts"), session.state.get("py_files"), is_real(cfg)),
        }
    while True:
        values["LEMMAS"] = accepted_sources(run, records, cfg["shown_top_recipes"], lemma_chars)
        values["NOTES"] = latest_notes(run, k, notes_chars)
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
             "trimmed": trimmed, "template": template, "lane": "open",
             "stalled": stalled(records, k, cfg["open_lane"]["stall_rounds"]) if not phase else False}
    if phase:
        stats.update(phase=phase, workflow_mode=workflow.PYTHON_THEN_LEAN)
    if unread:  # for the log: the prompt says nothing about these proofs' readiness for the seed check
        stats["lock_unread"] = unread
    return Prompt(part1, part2, stats)
