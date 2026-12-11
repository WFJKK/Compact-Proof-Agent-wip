"""The agents of a free run after its proof agent (8 December 2026).

A free run's proof rounds are the proof agent's (core.open_lane.free_prompt). After them, in this order
(core.open_lane.stages runs them, each one round of the run, each resumable like any round):

    wrongness    `open_lane.wrongness: n` rounds. The agent proves inputs wrong: a checker that counts wrong
                 inputs with a proof that it never counts more than there are (the Lean service's claim for wrong
                 inputs, policy v24). With the best proof of correct inputs (C of T) and W wrong, the accuracy
                 lies between C / T and 1 - W / T.
    supervisor   `open_lane.supervisor`. One session of a fresh agent that reads the run's whole record (Run/,
                 core.open_lane.record), reviews it and tries one better idea. Its proofs are scored like any other
                 and reported as the supervisor's.
    (the lock)   the best scored proof of correct inputs, the supervisor's included, is locked here.
    cost         `open_lane.cost`. One session on the locked proof: how the checker's cost grows with the sizes
                 of the network, counted in Python (py/cost_formula.py) and proved in Lean as one theorem.
    code_review  `open_lane.code_review`. One session that reads the locked checker (core.open_lane.stages).

Every one of these sessions is a free session: the seven tools, the rules file, the run's libraries. Each has a
system message of its own (SYSTEM_PROMPTS) and a message built like the proof agent's, from a template with
slots. The blocks that describe the model and the tools are the proof agent's own, word for word, taken from its
template (free_blocks), so a change there changes every prompt.

The wrongness rounds and the supervisor go on from the run's workspace as a proof round does (carried modules,
py/, Research/), and are recorded with `stage`, so nothing of theirs enters the run's own frontier or score. What
a wrongness proof is scored by, on what the best proof of correct inputs left open (R = T - C):

    L_w = E + bill + certificate entries        F_w = L_w + gamma * c * max(0, R - W)        score = c * R / F_w

The subspace enters in two places only, both replaceable: R in the score, and one block of the prompt
(REMAINING SPACE). The claim itself is about the network alone: an input a sound proof certified is correct, so
every wrong input lies in the rest, and a proof of wrong inputs needs no word about which inputs were covered.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

from ..agent.build_prompt import CHARS_PER_TOKEN, Prompt, PromptError, TEMPLATES, fill, forbidden, load_template
from ..archive import RunDir
from ..scoring import fallback_cost_per_input, gamma_of
from . import covered, free_prompt, libraries, record, workflow

WRONGNESS, SUPERVISOR, COST, CODE_REVIEW = "wrongness", "supervisor", "cost", "code_review"
PRE = (WRONGNESS, SUPERVISOR)  # before the lock: they go on from the run's workspace and may submit scored proofs
ROLES = (WRONGNESS, SUPERVISOR, COST, CODE_REVIEW)
TEMPLATE = {WRONGNESS: "open_lane_wrongness_v1", SUPERVISOR: "open_lane_supervisor_v1", COST: "open_lane_cost_v1"}
LATER = "open_lane_later_v1"  # the first part of a locked session of a free run: the model, what a proof is, the tools

# The system message of each agent. The proof agent's is the owner's (core.open_lane.backends.FREE_SYSTEM_PROMPT);
# the supervisor's is the text approved on 8 December 2026; the other three follow the proof agent's.
SYSTEM_PROMPTS = {
    WRONGNESS: (
        "You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks compute. "
        "In this run, use what you learn about the model’s internal computation to build a compact proof of an upper "
        "bound on its accuracy: a proof of where its output is wrong. Use Python to develop and test hypotheses, and Lean "
        "to build checkers and prove them sound. You are free to choose the order. Submit a working checker when you "
        "expect it to improve the score. Only a scored receipt can establish a new best result."),
    SUPERVISOR: (
        "You are a senior mathematical mechanistic interpretability researcher. You supervise a research run in which an "
        "agent proved theorems about how a neural network computes. Read the run’s record, judge what it established and "
        "what it missed, and then try one better idea yourself. Use Python to test hypotheses, and Lean to build checkers "
        "and prove them sound. Only a receipt can establish a result."),
    COST: (
        "You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks compute. "
        "In this session, show how the cost of a finished proof’s checker grows with the sizes of the network: count its "
        "operations in Python, then prove the count in Lean. Nothing in this session is scored. Only an accepted lemma "
        "establishes the result."),
    CODE_REVIEW: (
        "You are a careful reader of Lean code. You read the checker of a finished proof about a neural network and say "
        "whether its count comes from what it computes on the network’s weights or from numbers of this network written "
        "into its code. You prove nothing and submit nothing. Use Python and Lean only to inspect and to test what you "
        "read."),
}

HEADINGS = ("GOAL", "MODEL AND LABELED INPUTS", "WHAT TO PROVE AND OPTIMIZE", "TOOLS AND WORKSPACE")
CLOSING_STARTS = "Use Python or Lean in whatever order"


class RoleError(ValueError):
    pass


# the proof agent's blocks ------------------------------------------------------------------------
def free_blocks() -> dict[str, str]:
    """The proof agent's template (part 1) by block, each with its heading: GOAL, MODEL, WHAT, TOOLS, and CLOSING
    (the paragraph after the tools, with the headings of the answer)."""
    part1, _ = load_template(workflow.TEMPLATE_FREE)
    lines = part1.splitlines()
    at = {h: i for i, line in enumerate(lines) for h in HEADINGS if line.strip() == h}
    if sorted(at) != sorted(HEADINGS) or [at[h] for h in HEADINGS] != sorted(at.values()):
        raise PromptError(f"the template {workflow.TEMPLATE_FREE} no longer has the blocks {', '.join(HEADINGS)} in that order")
    ends = [at[h] for h in HEADINGS[1:]] + [len(lines)]
    text = {h: "\n".join(lines[at[h]:end]).strip() for h, end in zip(HEADINGS, ends)}
    tools = text["TOOLS AND WORKSPACE"]
    cut = tools.find("\n\n" + CLOSING_STARTS)
    if cut < 0:
        raise PromptError(f"the template {workflow.TEMPLATE_FREE} no longer ends its tools block with the paragraph on answers")
    return {"GOAL": text["GOAL"], "MODEL": text["MODEL AND LABELED INPUTS"], "WHAT": text["WHAT TO PROVE AND OPTIMIZE"],
            "TOOLS": tools[:cut].strip(), "CLOSING": tools[cut:].strip()}


def load_parts(name: str) -> tuple[str, str]:
    """A role's template file as its two parts: what follows the line `PART 1: ...` and what follows the line
    `PART 2: ...` (each role words those two lines for itself)."""
    path = TEMPLATES / f"{name}.md"
    if not path.is_file():
        raise PromptError(f"no prompt template {name!r} in {TEMPLATES}")
    lines = path.read_text().splitlines()
    marks = [i for i, line in enumerate(lines) if line.startswith(("PART 1: ", "PART 2: "))]
    if len(marks) != 2 or not lines[marks[0]].startswith("PART 1: ") or not lines[marks[1]].startswith("PART 2: "):
        raise PromptError(f"template {name} does not have one `PART 1: ...` line and then one `PART 2: ...` line")
    return ("\n".join(lines[marks[0] + 1:marks[1]]).strip() + "\n", "\n".join(lines[marks[1] + 1:]).strip() + "\n")


def template(name: str) -> tuple[str, str]:
    """A role's template with the proof agent's blocks put in ({MODEL_BLOCK}, {TOOLS_BLOCK}, {CLOSING_BLOCK}); the
    slots inside those blocks are filled with every other slot."""
    part1, part2 = load_parts(name)
    b = free_blocks()
    for slot, block in (("{MODEL_BLOCK}", b["MODEL"]), ("{TOOLS_BLOCK}", b["TOOLS"]), ("{CLOSING_BLOCK}", b["CLOSING"])):
        part1 = part1.replace(slot, block)
    return part1, part2


def _num(x: float) -> str:
    return f"{x:,.0f}" if abs(x - round(x)) < 1e-9 or abs(x) >= 1e6 else f"{x:,.2f}"


def units(cfg: dict) -> tuple[str, str]:
    return ("cell", "cells") if free_prompt.is_real(cfg) else ("input", "inputs")


# the run's proofs --------------------------------------------------------------------------------
def right_proofs(records: list[dict], entry: dict) -> list[dict]:
    """The scored proofs of correct inputs of the network, whoever made them (the proof agent, the supervisor),
    the one that finishes cheapest first; among equals the later one."""
    from .stages import finishing_total

    mine = [r for r in records if r.get("lane") == "open" and r.get("status") == "ok" and r.get("network") == entry["id"]
            and r.get("claim") != "wrong" and r.get("stage") in (None, SUPERVISOR) and r["round"] >= 1 and r.get("certified")]
    return sorted(mine, key=lambda r: (finishing_total(r, entry, records), -r["round"], -r["attempt"], -(r.get("submission") or 0)))


def wrong_proofs(records: list[dict], entry: dict) -> list[dict]:
    """The scored proofs of wrong inputs of the network, the one with the most wrong inputs first, then the shorter."""
    mine = [r for r in records if r.get("lane") == "open" and r.get("status") == "ok" and r.get("network") == entry["id"]
            and r.get("claim") == "wrong" and r.get("certified")]
    return sorted(mine, key=lambda r: (-r["certified"], r["length"], -r["round"]))


def wrong_evaluator(cfg: dict, entry: dict, records: list[dict]) -> dict:
    """The numbers a proof of wrong inputs is scored with: T, C (the best proof of correct inputs), R = T - C,
    K_w (the reference count of wrong inputs), E, c, gamma, and the best F_w so far (c * R with none)."""
    T, K = int(entry["n_inputs"]), int(entry["real_correct"])
    best = right_proofs(records, entry)
    C = int(best[0]["certified"]) if best else 0
    c, _ = fallback_cost_per_input(entry, records)
    gamma = gamma_of(entry)  # a run's networks carry its finishing_gamma (core.loop.select_networks)
    ev = {"claim": "wrong", "T": T, "C": C, "R": T - C, "K_w": T - K, "E": int(entry["E"]), "c": c, "gamma": gamma,
          "network": entry["id"], "right": best[0]["record_id"] if best else None}
    done = [wrong_arithmetic(ev, r["certified"], r["length"])["finishing_cost"] for r in wrong_proofs(records, entry)]
    ev["best_F"] = min(done + [c * ev["R"]])
    return ev


def wrong_arithmetic(ev: dict, count: int, length: int) -> dict:
    """What follows from a count W of wrong inputs and a length: F_w, the score of that proof alone, the accuracy
    range with the best proof of correct inputs, and whether it beats the best F_w this session began with."""
    left = max(0, ev["R"] - int(count))
    F = int(length) + ev["gamma"] * ev["c"] * left
    base = ev["c"] * ev["R"]
    counts = int(count) > 0
    out = {"claim": "wrong", "wrong": int(count), "length": int(length), "finishing_cost": F,
           "score": max(1.0, base / F) if counts and F > 0 else 1.0, "left_open": left,
           "accuracy_between": [ev["C"] / ev["T"], 1 - int(count) / ev["T"]]}
    if ev.get("best_F") is not None:
        out["best_finishing_cost_before"] = ev["best_F"]
        out["improves"] = bool(counts and F < ev["best_F"])
    if not counts:
        out["note"] = "a proof that counts no wrong input does not enter the score"
    return out


def accuracy_range(entry: dict, records: list[dict]) -> dict:
    """What the run's proofs certify of the accuracy: C / T from the best proof of correct inputs, 1 - W / T from
    the best proof of wrong inputs (None without one)."""
    T = int(entry["n_inputs"])
    right, wrong = right_proofs(records, entry), wrong_proofs(records, entry)
    C = int(right[0]["certified"]) if right else 0
    W = int(wrong[0]["certified"]) if wrong else None
    return {"T": T, "C": C, "W": W, "low": C / T, "high": None if W is None else 1 - W / T,
            "right": right[0]["record_id"] if right else None, "wrong": wrong[0]["record_id"] if wrong else None}


def range_text(rng: dict) -> str:
    low = f"at least {100 * rng['low']:.4f}% (C / T = {rng['C']:,} / {rng['T']:,})"
    if rng["high"] is None:
        return low + "; no upper bound is certified"
    return low + f" and at most {100 * rng['high']:.4f}% (1 − W / T, W = {rng['W']:,})"


# what the prompts say ----------------------------------------------------------------------------
WHAT_TO_PROVE_WRONG = ("An input is wrong when some competing logit equals or exceeds the logit of its target label. Prove that "
                       "for any weights, certificate, and optional plan, if your checker returns W, then W ≤ numWrong graph w task.")
WRONG_STATEMENTS = (
    "∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
    "  CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numWrong graph w task",
    "∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
    "  CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numWrong graph w task")
# on a network that reads real numbers the count is of cells, and the claim an upper bound on the probability of a
# correct answer (the Lean service's policy v25, CompactCheck/SpecWrongReal.lean)
WHAT_TO_PROVE_WRONG_REAL = ("A real input is wrong when some competing logit equals or exceeds the logit of its target "
                            "label. Prove that for any weights whose table of cut-point bounds is right, any certificate, "
                            "and optional plan, if your checker returns W, then WrongCellsBound W graph w task, which says "
                            "P(correct) ≤ 1 − W/T: the network answers its random input correctly with probability at most "
                            "1 − W/T. Any proof of this statement is accepted. Counting cells is one way: W cells on which "
                            "every real input is wrong give the bound; prove W ≤ numCellsWrong graph w task and end with "
                            "wrongCellsBound_of_le.")
WRONG_STATEMENTS_REAL = (
    "∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
    "  QuantileBounds task.bins w →\n"
    "  CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → WrongCellsBound n graph w task",
    "∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),\n"
    "  QuantileBounds task.bins w →\n"
    "  CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → WrongCellsBound n graph w task")
WRONG_IMPORT = {False: "CompactCheck.SpecWrong", True: "CompactCheck.SpecWrongReal"}  # the module a proof imports


def what_to_prove_wrong(cfg: dict) -> str:
    return WHAT_TO_PROVE_WRONG_REAL if free_prompt.is_real(cfg) else WHAT_TO_PROVE_WRONG


def wrong_reference_kind(cfg: dict) -> str:
    """What K_w is: the reference count of wrong inputs on tokens; on real inputs an estimate, which no count
    of wrong cells reaches."""
    if free_prompt.is_real(cfg):
        return ("an estimate: T times the sampled probability of a wrong answer; no count of wrong cells reaches it, "
                "since a cell that the network's errors cut through is neither right nor wrong at every point")
    return "reference count of wrong inputs"


def lean_block(text: str) -> str:
    return "```lean\n" + text.rstrip() + "\n```"


def wrong_definitions(cfg: dict) -> str:
    from .prompt import _read
    from . import surface as surfaces

    surface = surfaces.of_run(cfg)
    real = free_prompt.is_real(cfg)
    spec_file = surfaces.wrong_spec(cfg["open_lane"])
    spec = _read(free_prompt._project(cfg), spec_file, surface)
    plain, planned = WRONG_STATEMENTS_REAL if real else WRONG_STATEMENTS
    return (f"Lean, from {spec_file} (a module of yours imports {WRONG_IMPORT[real]}):\n{lean_block(spec)}\n"
            "The statement the service builds for your checker D, which your soundness theorem must match exactly:\n"
            f"{lean_block(plain)}\nand for a checker with a plan, D : List Nat → Checker:\n{lean_block(planned)}\n"
            "Python, from a receipt's count W, its bill and its certificate:\n"
            "```python\n"
            "L_w = E + bill + len(certificate)     # full length; a plan is not charged\n"
            "F_w = L_w + gamma * c * max(0, R - W) # cost of settling the rest\n"
            "score = c * R / F_w\n"
            "```")


def rest_access(verdict: dict | None, cfg: dict) -> str:
    """How the wrongness agent reaches what the best proof left open: the proof's covered function, where the
    pipeline's check found that it describes the proof."""
    unit, many = units(cfg)
    if verdict and verdict.get("status") == "ok" and verdict.get("describes") and verdict.get("on") == "points":
        return (f"py/{covered.NAME} holds covered_points(x), which marks the real inputs that proof covers (it bounds the "
                "probability of a set of real inputs, not a count of whole cells): the rest is where it returns False. The "
                f"pipeline checked it (run on {verdict['rows']:,} real inputs drawn from the standard normal distribution): it "
                "marks about the share the proof certifies, and every marked input tested is one the network answers "
                "correctly.")
    if verdict and verdict.get("status") == "ok" and verdict.get("describes"):
        how = ("run on every " + unit if verdict["how"] == "every input" else f"run on {verdict['rows']:,} drawn {many}")
        return (f"py/{covered.NAME} holds covered(inputs), which marks the {many} that proof certifies: the rest is where it "
                f"returns False. The pipeline checked it ({how}): it marks as many as the proof certifies, and every marked "
                f"{unit} tested is one the network answers correctly.")
    if verdict and verdict.get("status") == "ok":
        return (f"py/{covered.NAME} holds covered(inputs), written to mark the {many} that proof certifies, but the pipeline's "
                f"check found that it does not describe the proof ({verdict['why']}). Do not rely on it.")
    return (f"No function that marks the certified {many} came with that proof, so the rest is not available as code. You do "
            "not need it: find the wrong ones by running the model against labels.")


def best_right_text(cfg: dict, entry: dict, records: list[dict]) -> str:
    unit, many = units(cfg)
    best = right_proofs(records, entry)
    if not best:
        return "none: brute force only"
    r = best[0]
    who = " (the supervisor's)" if r.get("stage") == SUPERVISOR else ""
    return (f"round {r['round']}, submission {r.get('submission')}{who}: C = {r['certified']:,} of T = {int(entry['n_inputs']):,} "
            f"{many} ({100 * r['certified'] / entry['n_inputs']:.4f}%), length {r['length']:,}")


def best_wrong_text(cfg: dict, entry: dict, records: list[dict], planned: bool) -> str:
    unit, many = units(cfg)
    best = wrong_proofs(records, entry)
    if not best:
        return "none yet" if planned else "none: this run had no rounds for it"
    r = best[0]
    return f"round {r['round']}, submission {r.get('submission')}: W = {r['certified']:,} wrong {many}, length {r['length']:,}"


def wrong_incumbent(ev: dict, entry: dict, records: list[dict], many: str) -> str:
    base = ev["c"] * ev["R"]
    best = wrong_proofs(records, entry)
    if not best:
        return f"brute force on the rest. No scored proof of wrong {many} yet: W = 0, F_w = c × R = {_num(base)}, score 1.000."
    scored = min(((wrong_arithmetic(ev, r["certified"], r["length"]), r) for r in best), key=lambda p: p[0]["finishing_cost"])
    a, r = scored
    line = (f"W = {r['certified']:,} of R = {ev['R']:,} (K_w = {ev['K_w']:,}), L_w = {r['length']:,}, "
            f"F_w = L_w + γ × c × {a['left_open']:,} = {_num(a['finishing_cost'])}")
    if a["finishing_cost"] >= base:
        return (f"brute force on the rest, F_w = c × R = {_num(base)}, score 1.000. Your best scored proof (round {r['round']}, "
                f"submission {r.get('submission')}) does not beat it: {line}.")
    return (f"a scored proof (round {r['round']}, submission {r.get('submission')}): {line}, score {base / a['finishing_cost']:.3f} "
            f"(c × R = {_num(base)}). Beat F_w = {_num(a['finishing_cost'])}.")


def role_receipts(records: list[dict], rounds: list[int], many: str) -> str:
    """The submissions of the given rounds, one line each."""
    lines = []
    for r in records:
        if r["round"] not in rounds or r.get("status") in (None, "no_submission"):
            continue
        what = "wrong" if r.get("claim") == "wrong" else "correct"
        head = f"round {r['round']} submission {r.get('submission')}: "
        if r["status"] == "ok":
            lines.append(head + f"accepted and scored: {r['certified']:,} {what} {many}, length {r['length']:,}")
        elif r["status"] == "lemma":
            lines.append(head + f"a lemma, accepted: {(r.get('statement') or '')[:200]}")
        elif r["status"] == "verified":
            lines.append(head + f"accepted, not scored: {(r.get('error') or '')[:300]}")
        else:
            lines.append(head + f"{r['status']}: {(r.get('error') or '')[:300]}")
    return ("\n" + "\n".join(lines)) if lines else "none yet"


def _shared(cfg: dict, folder, entries: list[dict], records: list[dict], role: str) -> dict:
    """The proof agent's own values for the blocks every role shares, with the workspace line on py/covered.py
    only where the session may submit a proof of correct inputs, and the one on py/covered_wrong.py where it may
    submit a proof of wrong inputs (the wrongness agent; the supervisor of a run that takes such proofs)."""
    from . import surface as surfaces

    entry = free_prompt.the_network(entries)
    space = folder.input_space(entry["setting"])
    wrong = surfaces.wrong_inputs(cfg["open_lane"])
    lines = []
    if role == SUPERVISOR:
        lines.append(covered.prompt_line(free_prompt.is_real(cfg), space))
    if wrong and role in (WRONGNESS, SUPERVISOR):
        lines.append(covered.prompt_line(free_prompt.is_real(cfg), space, wrong=True))
    return free_prompt.static_values(cfg, folder, entries, records, covered_line="\n".join(lines) if lines else False)


def _checked(part1: str, folder) -> str:
    leaked = [t for t in forbidden(folder) if t in part1]
    if leaked:
        raise PromptError(f"the model folder puts forbidden strings into the prompt: {leaked}")
    free_prompt.not_told(folder, {"the prompt's first part": part1})
    return part1


def _stats(part1: str, part2: str, name: str, role: str) -> dict:
    return {"chars": len(part1) + len(part2), "tokens_estimate": (len(part1) + len(part2)) // CHARS_PER_TOKEN, "trimmed": [],
            "template": name, "lane": "open", "stage": role, "phase": workflow.FREE, "workflow_mode": workflow.FREE}


def _session(cfg: dict, run: RunDir, k: int, entries: list[dict], role: dict):
    from .session import Session, ToolError

    try:
        return Session.create(run.round_path(k) / "attempt_0" / "open_lane", cfg, cfg["model"], entries, run.path, role=role)
    except ToolError as exc:
        raise PromptError(f"the session cannot be made: {exc}") from exc


def _give_covered(session, run: RunDir, entry: dict, records: list[dict], verdict: dict | None,
                  wrong_verdict: dict | None = None) -> None:
    """The covered function of the best proof of correct inputs, as the pipeline checked it, in the session's
    Python workspace: what its prompt says of py/covered.py is then true of the file it finds. With
    wrong_verdict, the same for py/covered_wrong.py and the proof of the most wrong inputs (the supervisor: the
    wrongness agent keeps its own)."""
    from .stages import submission_dir

    for best, v, wrong in ((right_proofs(records, entry), verdict, False), (wrong_proofs(records, entry), wrong_verdict, True)):
        if not best or not v or v.get("status") != "ok":
            continue
        src = submission_dir(run, best[0]) / covered.name_of(wrong)
        if src.is_file():
            session.put_python(covered.name_of(wrong), src.read_bytes())


# wrongness ---------------------------------------------------------------------------------------
def wrongness_values(cfg: dict, folder, entry: dict, records: list[dict], verdict: dict | None) -> tuple[dict, dict]:
    ev = wrong_evaluator(cfg, entry, records)
    unit, many = units(cfg)
    values = {**_shared(cfg, folder, [entry], records, WRONGNESS),
              "C": f"{ev['C']:,}", "T": f"{ev['T']:,}", "R": f"{ev['R']:,}", "K_W": f"{ev['K_w']:,}", "E": f"{ev['E']:,}",
              "C_UNIT": f"{ev['c']:.10g}", "GAMMA": f"{ev['gamma']:g}", "REST_ACCESS": rest_access(verdict, cfg),
              "K_W_KIND": wrong_reference_kind(cfg), "WHAT_TO_PROVE_WRONG": what_to_prove_wrong(cfg),
              "WRONG_DEFINITIONS": wrong_definitions(cfg)}
    return values, ev


def build_wrongness(cfg: dict, folder, entries: list[dict], run: RunDir, k: int, rounds: list[int], verdict: dict | None) -> Prompt:
    """The prompt of a wrongness round: round k of the run, one of `rounds`."""
    entry = free_prompt.the_network(entries)
    records = [r for r in run.read_archive() if r["round"] < k]
    part1_t, part2_t = template(TEMPLATE[WRONGNESS])
    values, ev = wrongness_values(cfg, folder, entry, records, verdict)
    part1 = _checked(fill(part1_t, values), folder)
    session = _session(cfg, run, k, entries, {"name": WRONGNESS, "claim": "wrong", "cells": free_prompt.is_real(cfg)})
    session.set_evaluator(ev)
    _give_covered(session, run, entry, records, verdict)
    i = rounds.index(k) + 1
    _, many = units(cfg)
    part2 = fill(part2_t, {"UNITS": many, "ROUND": i, "TOTAL_ROUNDS": len(rounds), "ROUNDS_AFTER_THIS": len(rounds) - i,
                           "INCUMBENT": wrong_incumbent(ev, entry, records, many),
                           "RECENT_RECEIPTS": role_receipts(records, [r for r in rounds if r < k], many),
                           "HANDOFF": free_prompt.handoff(cfg, run, records, k, session, free_prompt.MAX_NOTES_CHARS, 0),
                           "BUDGETS": free_prompt.budgets(cfg)})
    return Prompt(part1, part2, _stats(part1, part2, TEMPLATE[WRONGNESS], WRONGNESS))


# the supervisor ----------------------------------------------------------------------------------
def round_summary(cfg: dict, run: RunDir, records: list[dict], k: int, stages: dict) -> str:
    """One line per round before k: whose it was, what was submitted and how it ended."""
    _, many = units(cfg)
    whose = {r: name for name, st in (stages or {}).items() for r in (st.get("rounds") or [st.get("round")]) if r}
    lines = []
    for j in range(1, k):
        mine = [r for r in records if r["round"] == j]
        scored = [r for r in mine if r.get("status") == "ok"]
        kind = {WRONGNESS: "wrong inputs", None: "the proof agent"}.get(whose.get(j), whose.get(j))
        if scored:
            best = max(scored, key=lambda r: r["certified"])
            what = "wrong" if best.get("claim") == "wrong" else "correct"
            said = f"{len(mine)} submission(s), {len(scored)} scored; the largest count {best['certified']:,} {what} {many} at length {best['length']:,}"
        else:
            other = [r for r in mine if r.get("status") not in (None, "no_submission")]
            said = f"{len(other)} submission(s), none scored" if other else "no submission"
        lines.append(f"round {j} ({kind}): {said}")
    return ("\n" + "\n".join(lines)) if lines else "none"


def open_access(wrong_verdict: dict | None, cfg: dict) -> str:
    """How the supervisor reaches the inputs no proof settles: the function saved with the proof of the most wrong
    inputs, where the pipeline's check found that it describes that proof, beside the covered function."""
    unit, many = units(cfg)
    name = covered.WRONG_NAME
    if wrong_verdict and wrong_verdict.get("status") == "ok" and wrong_verdict.get("describes") and \
            wrong_verdict.get("on") == "points":
        return (f"py/{name} holds covered_wrong_points(x), which marks the real inputs the best proof of wrong {many} "
                "proves wrong, checked the same way on drawn real inputs: it marks about the share that proof certifies, and "
                "every marked input tested is one the network answers wrongly. A real input is open where neither function "
                "marks it (a function on cells marks a real input when it marks the cell the input lies in).")
    if wrong_verdict and wrong_verdict.get("status") == "ok" and wrong_verdict.get("describes"):
        return (f"py/{name} holds covered_wrong(inputs), which marks the {many} the best proof of wrong {many} proves wrong, "
                f"checked the same way: it marks as many as that proof certifies, and every marked {unit} tested is one the "
                f"network answers wrongly. {'An' if unit[0] in 'aeiou' else 'A'} {unit} is open where both functions return False.")
    if wrong_verdict and wrong_verdict.get("status") == "ok":
        return (f"py/{name} holds covered_wrong(inputs), written to mark the {many} the best proof of wrong {many} proves "
                f"wrong, but the pipeline's check found that it does not describe that proof ({wrong_verdict['why']}). Do not "
                "rely on it.")
    return (f"No function that marks the {many} proved wrong came with the best proof of wrong {many}, so the open ones are "
            "not available as code.")


def remaining_space(cfg: dict, entry: dict, records: list[dict], verdict: dict | None, wrong_verdict: dict | None = None) -> str:
    """The three parts of the input space as the supervisor is told them: certified correct, certified wrong, and
    open; how to reach the open part as code; and what to do with it (the owner's, 8 December 2026: an agent that
    has read everything works on what no proof settles, from either side)."""
    unit, many = units(cfg)
    rng = accuracy_range(entry, records)
    R = rng["T"] - rng["C"]
    said = f"R = T − C = {R:,} {many} are not certified correct"
    if rng["W"] is None:
        return said + ". " + rest_access(verdict, cfg)
    said += f"; of them {rng['W']:,} are certified wrong and {R - rng['W']:,} are open"
    return (said + ". " + rest_access(verdict, cfg) + " " + open_access(wrong_verdict, cfg) + " " + open_kinds(cfg))


def open_kinds(cfg: dict) -> str:
    """What an open unit can be. An input on tokens is correct or wrong. A cell on real inputs can be neither (the
    owner's, 11 December 2026: the sentence said every open cell is correct or wrong, against SpecWrongReal.lean),
    so a count of cells has a ceiling on both sides."""
    if free_prompt.is_real(cfg):
        return ("Each open cell is correct and not yet certified, wrong and not yet proved wrong, or neither: on real "
                "inputs a cell can hold both right and wrong inputs, and then no count of cells settles it, on either "
                "side. A proof that bounds the probability another way is not limited to whole cells. Settle as much "
                "of the open part as you can, from either side.")
    return ("Each open input is either correct and not yet certified, or wrong and not yet proved wrong: settle as many "
            "as you can, from either side.")


def try_order(cfg: dict, wrong: bool) -> str:
    """What the supervisor tries, in which order (the owner's, 8 December 2026): first a better compact proof of
    correct inputs; with one, more of the smaller rest proved wrong; without one, a better proof of wrong inputs.
    A proof of wrong inputs needs no redoing when the coverage changes: it is about the network alone."""
    unit, many = units(cfg)
    first = (f"Aim first at a better compact proof of correct {many}: one that certifies more of them, or the same more "
             "cheaply.")
    # counts add only inside one proof: the count of a proof is what the lock, the score and the range rest on
    one = (f" A count adds only inside one proof: to certify more {many}, extend the best proof's checker so that one "
           "proof certifies them all; a second proof for the rest alone adds nothing to it.")
    if not wrong:
        return first + one
    return (first + f" If you get one, the proof of wrong {many} still stands, since a certified {unit} cannot be wrong, and "
            f"the rest left open is smaller: go on and prove more of that rest wrong. If you get none, use your idea on the "
            f"wrong {many} instead and improve the proof of wrong {many}." + one + f" The same holds for the wrong {many}.")


def own_rounds(cfg: dict, run: RunDir, records: list[dict], k: int, rounds: list[int], session) -> str:
    """What a supervisor with more than one round is told of its rounds: which this is, and in a later one its own
    answer and workspace of the round before. Nothing for a supervisor with one round."""
    if len(rounds) < 2:
        return ""
    i = rounds.index(k) + 1
    head = f"ROUND {i} OF {len(rounds)} of your work. Rounds of yours after this one: {len(rounds) - i}."
    if i == 1:
        return head + " Research/, py/, Candidate/ and your answer pass to your next round.\n"
    return (head + " Go on from your own round before this one: do not repeat its review, and say under REVIEW only what you "
            "now see differently.\nYour answer of the latest round, research files, and carried Lean modules: "
            + free_prompt.handoff(cfg, run, records, k, session, free_prompt.MAX_NOTES_CHARS, 0) + "\n")


def build_supervisor(cfg: dict, folder, entries: list[dict], run: RunDir, k: int, state: dict, verdict: dict | None,
                     rounds: list[int] | None = None, wrong_verdict: dict | None = None) -> Prompt:
    """The prompt of a supervisor's round: round k of the run, one of `rounds` (one round unless the run gives it
    more)."""
    from . import surface as surfaces

    entry = free_prompt.the_network(entries)
    records = [r for r in run.read_archive() if r["round"] < k]
    part1_t, part2_t = template(TEMPLATE[SUPERVISOR])
    real = free_prompt.is_real(cfg)
    wrong = surfaces.wrong_inputs(cfg["open_lane"])
    session = _session(cfg, run, k, entries, {"name": SUPERVISOR, "claim": "either" if wrong else None, "record": True,
                                               "cells": real})
    ev = free_prompt.evaluator(cfg, entry, records)  # its receipts are the ordinary ones: the run's own score
    _, best_F = free_prompt.incumbent(cfg, entry, [r for r in records if not r.get("stage")], ev)
    session.set_evaluator({**{key: ev[key] for key in ("T", "K", "E", "B", "c", "gamma")}, "best_F": best_F, "network": entry["id"]})
    _give_covered(session, run, entry, records, verdict, wrong_verdict)
    values = {**_shared(cfg, folder, [entry], records, SUPERVISOR),
              "WHAT_TO_PROVE": free_prompt.WHAT_TO_PROVE[real],
              "WHAT_TO_PROVE_WRONG": ((what_to_prove_wrong(cfg) + f" A proof of wrong {units(cfg)[1]} is submitted with "
                                       "\"claim\": \"wrong\" in its scored block, and its module imports "
                                       f"{WRONG_IMPORT[real]}.") if wrong else ""),
              "RECORD_MAP": record.map_text(run.path, k),
              "TRY_ORDER": try_order(cfg, wrong),
              "LIBRARY_IDEAS": free_prompt.library_ideas(libraries.of_run(cfg))}
    part1 = _checked(fill(part1_t, values), folder)
    rng = accuracy_range(entry, records)
    planned = bool(cfg["open_lane"].get("wrongness"))
    part2 = fill(part2_t, {"UNITS": units(cfg)[1], "OWN_ROUNDS": own_rounds(cfg, run, records, k, rounds or [k], session),
                           "ROUND_SUMMARY": round_summary(cfg, run, records, k, state.get("stages")),
                           "RIGHT_PROOF": best_right_text(cfg, entry, records),
                           "WRONG_PROOF": best_wrong_text(cfg, entry, records, planned),
                           "REMAINING_SPACE": remaining_space(cfg, entry, records, verdict, wrong_verdict),
                           "ACCURACY_RANGE": range_text(rng), "BUDGETS": free_prompt.budgets(cfg)})
    return Prompt(part1, part2, _stats(part1, part2, TEMPLATE[SUPERVISOR], SUPERVISOR))


# the cost round ----------------------------------------------------------------------------------
COST_FILE = "cost_formula.py"


def shape_costs(folder, sizes: dict) -> dict | None:
    """Brute force on a network of these sizes, from its shapes alone (core.check.checker): T inputs, the bill p
    of one forward pass, and E. None for a network on real inputs, or where the model cannot be built so."""
    import numpy as np

    from .. import inputs
    from ..check.checker import Counter, build_any, make_program

    if folder.task.ENCODING == "real":
        return None
    try:
        space = folder.task.input_space(sizes)
        module = folder.module_class(**sizes)
        weights = {k: v.detach().numpy() for k, v in module.state_dict().items()}
        counter = Counter()
        prog = make_program(build_any(module), weights, counter, space)
        E = counter.total
        one = Counter()
        tok = np.zeros((1, len(space)), dtype=np.int64)
        prog.run_singles(tok, np.asarray(folder.task.label(tok, sizes), dtype=np.int64), one)
        return {"T": inputs.n_inputs(space), "p": one.total, "E": E}
    except Exception:
        return None


def brute_force_text(cfg: dict, folder, entry: dict) -> str:
    """Brute force's cost in the sizes, as the pipeline states it: T × p + E, with the forward pass's bill at this
    network's sizes and at each size doubled (measured on the shapes; nothing here depends on weights)."""
    sizes = dict(folder.sizes(entry["setting"]))
    unit, many = units(cfg)
    here = shape_costs(folder, sizes)
    if here is None:
        T = int(entry["n_inputs"])
        return (f"T × c, with T the number of {many} ({T:,} on this network) and c the price of settling one {unit} on its "
                f"own ({(entry['B']) / T:.10g}); B = {entry['B']:,} on this network")
    rows = [f"at this network's sizes: T = {here['T']:,}, p = {here['p']:,}, E = {here['E']:,}, B = {here['T'] * here['p'] + here['E']:,}"]
    for name, value in sizes.items():
        if not isinstance(value, int) or isinstance(value, bool):
            continue
        other = shape_costs(folder, {**sizes, name: 2 * value})
        if other is not None and other["T"] <= 10 ** 30:
            rows.append(f"with {name} = {2 * value} and the rest as here: T = {other['T']:,}, p = {other['p']:,}, E = {other['E']:,}")
    return ("T × p + E, with T the number of inputs, p the bill of one forward pass and E the number of weights. The pipeline "
            "measured p and E on networks of these shapes:\n" + "\n".join("- " + r for r in rows))


def cost_values(cfg: dict, folder, entry: dict, locked: dict, lock: dict, receipt: dict) -> dict:
    from .stages import from_result, locked_text

    scoring = receipt.get("scoring") or {}
    return {"LOCKED": from_result(locked), "LOCKED_MODULES": locked_text(lock), "CHECKER": lock["checker"],
            "SIZES": ", ".join(f"{k}={v}" for k, v in folder.sizes(entry["setting"]).items()),
            "BILL": f"{int(scoring.get('bill') or 0):,}", "BRUTE_FORMULA": brute_force_text(cfg, folder, entry),
            "COST_FILE": f"py/{COST_FILE}"}


COST_CHECK = r'''"""The pipeline's run of a cost round's py/cost_formula.py (core.open_lane.roles): one number."""
import importlib.util, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def make_proof(weights, info, knob):
    sys.path.append(os.path.join(HERE, "py"))
    spec = importlib.util.spec_from_file_location("cost_formula", os.path.join(HERE, "py", "cost_formula.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    with open(os.path.join(HERE, "given", "proof.json")) as f:
        given = json.load(f)
    value = mod.cost(dict(info["sizes"]), given["plan"])
    return {"cost": int(value) if float(value) == int(value) else float(value)}
'''


def cost_formula_check(cfg: dict, folder, entry: dict, py_dir: Path, bill: int, plan, run_path: Path | None = None) -> dict:
    """Whether py/cost_formula.py's cost(sizes, plan) returns the locked proof's bill at this network's sizes:
    {status: ok | missing | failed, agrees, value, bill, why}. Run in the sandbox run_python uses."""
    from ..runner import Limits, run_recipe
    from ..sandbox import choose, protected_paths
    from ..zoo import load_weights

    out = {"status": "missing", "agrees": False, "bill": int(bill), "why": f"no py/{COST_FILE} was left by the session"}
    if not (Path(py_dir) / COST_FILE).is_file():
        return out
    limits = Limits.from_config({"time_limit_s": cfg["time_limit_s"], "memory_limit_mb": cfg["memory_limit_mb"],
                                 "max_proof_mb": cfg["max_proof_mb"], "threads_per_recipe": cfg["threads_per_recipe"]})
    sb = choose({"sandbox": cfg["sandbox"], "sandbox_image": cfg.get("sandbox_image", "auto-research-compact-proof-sandbox:1")},
                protected_paths(None, folder, run_path))  # the agent's code sees its own files and nothing of the run
    info = {"sizes": folder.sizes(entry["setting"]), "input_space": folder.input_space(entry["setting"])}
    ex = run_recipe(COST_CHECK, folder.source(), load_weights(folder, entry["id"]), info, 0.0, limits, cfg.get("sandbox_dir"),
                    sandbox=sb, helpers=False, workspace=Path(py_dir),
                    inputs={"given/proof.json": json.dumps({"plan": plan}).encode()})
    if ex.status != "ok" or not isinstance(ex.proof, dict) or "cost" not in ex.proof:
        return {**out, "status": "failed", "why": f"cost(sizes, plan) did not run to the end: ({ex.status}) {(ex.error or '').strip()[-400:]}"}
    value = ex.proof["cost"]
    agrees = isinstance(value, int) and value == int(bill)
    return {"status": "ok", "agrees": agrees, "value": value, "bill": int(bill),
            "why": "" if agrees else f"cost(sizes, plan) returns {value:,} at this network's sizes and the proof's bill is {int(bill):,}"}


# a locked session of a free run ------------------------------------------------------------------
REVIEW_EDITS = (
    ("The proof rounds of this run are over. The best of your scored proofs\nthat could be locked was of",
     "The proof rounds of this run are over. The best of its scored proofs\nthat could be locked was of"),
    (" What the first part of this message says about\nraising a score is background here. Read that proof's checker as someone\nwho did not write it,",
     " Read that proof's checker as someone\nwho did not write it,"),
)


def review_text(text: str) -> str:
    """The code review's text for a free run: its reader did not write the proof, and the first part of its
    message says nothing about a score."""
    for old, new in REVIEW_EDITS:
        if old not in text:
            raise PromptError("the code review's text no longer has the passages a free run's version changes")
        text = text.replace(old, new)
    return text


def later_part1(cfg: dict, folder, entry: dict, records: list[dict], role: str) -> str:
    """The first part of a locked session of a free run (the cost round, the code review): the model, what a
    proof is, and the tools, in the proof agent's own words."""
    part1_t, _ = template(LATER)
    values = {**_shared(cfg, folder, [entry], records, role), "WHAT_TO_PROVE": free_prompt.WHAT_TO_PROVE[free_prompt.is_real(cfg)]}
    return _checked(fill(part1_t, values), folder)


def shown_texts(cfg: dict, folder, entries: list[dict]) -> dict[str, str]:
    """What the sessions after a free run's proof rounds are sent, as far as it is known before the run: for the
    check a run makes before it starts (core.loop.check_surface)."""
    ol = cfg["open_lane"]
    entry = free_prompt.the_network(entries)
    out: dict[str, str] = {}
    if not workflow.is_free(cfg):
        return out
    if ol.get("wrongness"):
        values, _ = wrongness_values(cfg, folder, entry, [], None)
        part1_t, part2_t = template(TEMPLATE[WRONGNESS])
        out["the wrongness prompt's first part"] = fill(part1_t, values)
        out["the wrongness prompt's second part (its template)"] = part2_t
    if ol.get("supervisor"):
        space = folder.input_space(entry["setting"])
        ok = {"status": "ok", "describes": True, "how": "every input", "rows": 0}
        out["the supervisor's template"] = "\n".join((
            "".join(template(TEMPLATE[SUPERVISOR])), WHAT_TO_PROVE_WRONG, try_order(cfg, True), covered.prompt_line(False, space, wrong=True),
            rest_access(ok, cfg), open_access(ok, cfg), open_access({"status": "ok", "describes": False, "why": ""}, cfg),
            open_access(None, cfg)))
    if ol.get("cost"):
        out["the cost round's text"] = (TEMPLATES / f"{TEMPLATE[COST]}.md").read_text() + brute_force_text(cfg, folder, entry)
    if any(ol.get(key) for key in ("cost", "code_review")):
        out["the later sessions' first part"] = later_part1(cfg, folder, entry, [], COST)
    out["the system messages of the sessions after the proof rounds"] = "\n".join(SYSTEM_PROMPTS.values())
    return out
