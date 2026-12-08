"""After the proof rounds of an open-lane run: the seed check and the scaling question.

A run proves one network. When its proof rounds are over (the round limit, patience), up to two more
sessions follow, each one round of the run, each resumable like any round:

- seed_check (`open_lane.seed_check: {network: <id>}`): the checker of the run's best scored proof is locked
  (core.open_lane.lock) and run, unchanged, on a second network of the same model and sizes, trained from
  another seed. The agent writes the instance for that network and nothing else. What comes out is what a
  checker written for one network certifies on another: a copy of the first network's weights, or a plan
  made for its inputs, certifies nothing there. An accepted proof is the stage's result only when Lean
  finds the locked checker in the modules the service compiled for it (lock.same_checker).
- scaling (`open_lane.scaling: true`): the agent states how the locked checker's cost grows with the sizes
  of the network, compares it with brute force's, and proves what it can of that as lemmas. Never scored.
  Each lemma is recorded with whether Lean found the locked checker in its submission.

- code_review (`open_lane.code_review: true`): the locked checker is read, in a session that proves and
  submits nothing: does its count come from what it computes on the weights, or from numbers of this network
  written into its code? A checker computes for free on what its own code holds, the Lean service's size
  budget cannot keep a copy of a small network's weights out, and its last-bits test sees a copy only where
  it is compared exactly. The reader's answer (clean, suspect or unclear, and what it found) is an alarm for
  a person. It never decides a score.

In a run whose checker the service runs compiled (open_lane.instance compiled) a proof has no instance
theorem, so the whole proof is locked and the seed check's session writes no Lean: it gives the second
network's certificate and plan, and the service runs the locked checker there. Such a run's stages have their
own texts where the kernel run's speak of an instance (STAGE_TEXTS_COMPILED), and the first part of their
prompts is the compiled run's (workflow.general_template).

Lean not answering (no Lean, no compiled modules) decides nothing: the run halts and a resume asks again.

`stages.json` in the run folder records that the proof rounds are over, which proof was locked (or why none
could be), the round of each stage and what it found. Once it exists the run makes no more proof rounds.
A stage's records carry `stage` and never enter the run's frontier or score.
"""

from __future__ import annotations

import dataclasses
import json
from pathlib import Path

from ..agent.build_prompt import CHARS_PER_TOKEN, Prompt, PromptError, TEMPLATES, fill, forbidden, load_template
from ..archive import RunDir
from ..scoring import charge_per_input, gamma_of, with_gamma
from .lock import LockError, LockUnread, read_lock
from .prompt import static_values
from .records import proof_records
from . import answer, neutral, workflow
from .session import Session

STAGES = ("seed_check", "scaling", "code_review")
# the stages' texts in a run whose checker the service runs compiled, where they differ (open_lane.instance)
STAGE_TEXTS_COMPILED = {"seed_check": "open_lane_seed_check_v2", "scaling": "open_lane_scaling_v2"}
VERDICTS = ("clean", "suspect", "unclear")
STATE_FILE = "stages.json"


class StageError(ValueError):
    pass


# configuration -------------------------------------------------------------------------------
def planned(cfg: dict) -> list[str]:
    ol = cfg.get("open_lane") or {}
    if not ol.get("enabled"):
        return []
    return [s for s in STAGES if ol.get(s)]


def check_network(cfg: dict, folder, entries: list[dict], dev: list[dict]) -> dict | None:
    """The seed check's network, checked: a development network of the model (held-out networks stay for the
    final evaluation), of the same size setting as the run's one network and not that network, with E and B
    measured. None when the run has no seed check. `dev` are the model's development networks."""
    if planned(cfg) and len(entries) != 1:
        raise StageError(f"the seed check and the scaling question are for a run on one network; this run has "
                         f"{len(entries)} (set networks to one id)")
    spec = (cfg.get("open_lane") or {}).get("seed_check")
    if not spec:
        return None
    mine = entries[0]
    entry = next((e for e in dev if e["id"] == spec["network"]), None)
    if entry is None:
        raise StageError(f"open_lane.seed_check.network {spec['network']!r} is not a development network of {folder.name}")
    if entry["id"] == mine["id"]:
        raise StageError("open_lane.seed_check.network is the run's own network; name another seed")
    if entry["setting"] != mine["setting"]:
        raise StageError(f"open_lane.seed_check.network is of size setting {entry['setting']}, the run's network of "
                         f"{mine['setting']}: the seed check keeps the sizes and changes the seed")
    if entry.get("E") is None or entry.get("B") is None:
        raise StageError(f"E and B are missing for {entry['id']}; run python -m core.check.costs on the model folder")
    return with_gamma([entry], cfg)[0]  # scored with the run's gamma, as its own network


# the state -----------------------------------------------------------------------------------
def read_state(run: RunDir) -> dict | None:
    p = run.path / STATE_FILE
    return json.loads(p.read_text()) if p.is_file() else None


def write_state(run: RunDir, state: dict) -> None:
    tmp = run.path / (STATE_FILE + ".tmp")
    tmp.write_text(json.dumps(state, indent=1))
    tmp.replace(run.path / STATE_FILE)


def started(run: RunDir) -> bool:
    """True once the proof rounds are over for good: the run then makes no more of them."""
    return (run.path / STATE_FILE).is_file()


# which proof is locked ---------------------------------------------------------------------------
def submission_dir(run: RunDir, record: dict) -> Path:
    return (run.round_path(record["round"]) / f"attempt_{record['attempt']}" / "open_lane" / "submissions"
            / f"{int(record.get('submission') or 0):03d}")


def finishing_total(record: dict, entry: dict, records: list[dict]) -> float:
    """What finishing the network from this proof costs: its length plus brute force on every correct input
    it leaves out."""
    unit, _ = charge_per_input(entry, records)
    return record["length"] + max(0, (entry.get("real_correct") or 0) - record["certified"]) * unit


def scored_proofs(records: list[dict], entry: dict) -> list[dict]:
    """The run's scored open-lane proofs of its network, the one that finishes cheapest first (the proof the
    score rests on); among equals the later one."""
    mine = [r for r in proof_records(records) if r.get("lane") == "open" and r.get("status") == "ok" and r.get("network") == entry["id"]]
    return sorted(mine, key=lambda r: (finishing_total(r, entry, records), -r["round"], -r["attempt"], -(r.get("submission") or 0)))


def lean_project_of(cfg: dict) -> Path:
    return Path(cfg["open_lane"]["lean_project"]).expanduser().resolve()


def choose_lock(run: RunDir, records: list[dict], entry: dict, lean_project: Path) -> tuple[dict | None, dict | None, list[dict]]:
    """The proof to lock: the best scored proof that can be locked. Returns its lock, its record, and the
    better proofs passed over with the reason each could not be locked. A proof Lean could not be asked about
    is not passed over: the run halts there, with nothing decided, and can be resumed."""
    passed = []
    for r in scored_proofs(records, entry):
        d = submission_dir(run, r)
        try:
            return read_lock(d, lean_project), r, passed
        except LockUnread as exc:
            raise StageError(f"the proof rounds are over, and {r['record_id']} could not be read for the lock ({exc}); "
                             "the run halts before anything is locked and can be resumed")
        except LockError as exc:
            passed.append({"record_id": r["record_id"], "certified": r["certified"], "length": r["length"], "reason": str(exc)})
    return None, None, passed


def begin(run: RunDir, cfg: dict, entries: list[dict], check_entry: dict | None, why: str) -> dict:
    """The proof rounds are over: fix what is locked and which rounds the stages get. Written once."""
    records = run.read_archive()
    state = {"proof_rounds_ended": {"after_round": max([k for k in run.done_rounds()] or [0]), "why": why},
             "locked": None, "passed_over": [], "stages": {}}
    if len(entries) == 1:
        lock, record, passed = choose_lock(run, records, entries[0], lean_project_of(cfg))
        state["passed_over"] = passed
        if lock is not None:
            entry = entries[0]
            total = finishing_total(record, entry, records)
            state["locked"] = {
                "record_id": record["record_id"], "round": record["round"], "attempt": record["attempt"],
                "submission": int(record.get("submission") or 0), "submission_dir": str(submission_dir(run, record)),
                "network": entry["id"], "certified": record["certified"], "real_correct": entry.get("real_correct"),
                "length": record["length"], "B": entry["B"], "finishing_total": total, "ratio": entry["B"] / total,
                "gamma": gamma_of(entry), "digest": lock["digest"], "fingerprints": lock["fingerprints"], "modules": sorted(lock["modules"]),
                "free": lock["free"],
                "checker": lock["checker"], "sound": lock["sound"], "protected": lock["protected"],
                "protected_modules": lock["protected_modules"],
            }
    k = state["proof_rounds_ended"]["after_round"]
    for name in planned(cfg):
        if name == "seed_check" and check_entry is None:
            continue
        k += 1
        state["stages"][name] = {"round": k, "result": None}
        if name == "seed_check":
            state["stages"][name]["network"] = check_entry["id"]
    write_state(run, state)
    return state


# the prompts ---------------------------------------------------------------------------------
def _num(x: float) -> str:
    return f"{x:,.0f}" if float(x).is_integer() else f"{x:,.1f}"


def from_result(locked: dict) -> str:
    full = locked["certified"] >= (locked.get("real_correct") or 0)
    covered = (f"all {locked['certified']:,} inputs it answers correctly" if full else
               f"{locked['certified']:,} of the {locked['real_correct']:,} inputs it answers correctly")
    gamma = locked.get("gamma", 1.0)  # a lock written before 7 December 2026 has none: 1
    return (f"{covered}, at length {locked['length']:,} (brute force: {locked['B']:,}; finishing from it costs "
            f"{_num(locked['finishing_total'])}" + ("" if gamma == 1 else f" with gamma {gamma:g}") +
            f", a ratio of {locked['ratio']:.3f}).")


def locked_text(lock: dict) -> str:
    lines = [f"- {rel} ({len(text.splitlines())} lines)" for rel, text in lock["modules"].items()]
    lines.append(f"The checker is {lock['checker']}, its soundness theorem {lock['sound']}.")
    return "\n".join(lines)


def rename_text(lock: dict) -> str:
    if not lock["protected"]:
        return ""
    from .lock import lock_roles

    roles = lock_roles(lock)
    was = ", ".join(name for name in (roles.get(role) for role in ("network", "claim", "certificate", "plan")) if name)
    return (f" One change is made for you: where they name a protected module of the network they were written "
            f"for ({was}), they get the name of the module that holds the same for that call: its network's, and "
            "the one of its network, claimed count, certificate and plan.")


def stage_text(cfg: dict, name: str) -> Path:
    """The file with a stage's own text: the run's kind's, where the two kinds of run differ."""
    stem = STAGE_TEXTS_COMPILED.get(name) if workflow.is_compiled(cfg) else None
    return TEMPLATES / f"{stem or 'open_lane_' + name}.md"


def free_text(lock: dict) -> str:
    if not lock["free"] or lock.get("run") == "compiled":  # a proof the service ran has no instance to adapt
        return ""
    return (" The first network's instance (" + ", ".join(lock["free"]) + ") is in your workspace to read and adapt; "
            "saving over it is allowed.")


def seed_check_line(state: dict) -> str:
    """One or two sentences on what the seed check found, for the scaling session, the log and the status;
    empty without one. A session that ended without an accepted result, or with a proof whose checker could
    not be shown to be the locked one, is said to be that, never a measurement."""
    st = (state.get("stages") or {}).get("seed_check")
    if not st:
        return ""
    res = st.get("result")
    if res is None:
        return f"The seed check on {st['network']} has not been run."
    if res.get("outcome") == "unverified":
        first = res["accepted"][0]
        return (f"The seed check on {st['network']} is unverified: a scored proof was accepted ({first['certified']:,} "
                f"certified at length {first['length']:,}), but it could not be established that its checker is the "
                f"locked one ({first['why']}). That is not a measurement of how the locked checker transfers.")
    if res.get("outcome") != "certified":
        return (f"The seed check gave no accepted result on {st['network']} ({res.get('note') or 'no accepted submission'}). "
                "That is not a measurement: it does not say what the locked checker certifies there.")
    if not res["certified"]:
        return (f"The seed check: on {st['network']} the locked checker certifies none of the {res['real_correct']:,} inputs "
                f"that network answers correctly (a checked claim of 0, at length {res['length']:,}).")
    return (f"The seed check: on {st['network']} the locked checker certified {res['certified']:,} of the "
            f"{res['real_correct']:,} inputs that network answers correctly, at length {res['length']:,} (a ratio of "
            f"{res['ratio']:.3f} there, against {state['locked']['ratio']:.3f} on the network it was written for).")


def build_stage_prompt(cfg: dict, folder, run: RunDir, k: int, name: str, state: dict, entry: dict) -> Prompt:
    """The prompt of a stage's session: the run's part 1 (for the network of this session) and the stage's
    own second part. Opens the stage's session, which starts from the locked proof."""
    part1_t, _ = load_template(workflow.general_template(cfg))
    part1 = fill(part1_t, static_values(cfg, folder, [entry]))
    leaked = [t for t in forbidden(folder) if t in part1]
    if leaked:
        raise PromptError(f"the model folder puts forbidden strings into the prompt: {leaked}")
    locked = state["locked"]
    try:
        lock = read_lock(Path(locked["submission_dir"]), lean_project_of(cfg))
    except LockError as exc:
        raise StageError(f"the locked proof in {locked['submission_dir']} can no longer be read as it was locked ({exc}); the run halts")
    if lock["digest"] != locked["digest"] or lock["fingerprints"] != locked["fingerprints"]:
        raise StageError(f"the locked proof's modules in {locked['submission_dir']} changed since they were locked; the run halts")
    stage = {"name": name, "of": locked["record_id"], "submission": locked["submission_dir"], "lock": lock}
    Session.create(run.round_path(k) / "attempt_0" / "open_lane", cfg, cfg["model"], [entry], run.path, stage=stage)
    path = stage_text(cfg, name)
    if not path.is_file():
        raise PromptError(f"no prompt text {path.name} in {TEMPLATES}")
    n = entry["n_inputs"]
    values = {
        "FROM_NETWORK": locked["network"], "FROM_RESULT": from_result(locked),
        "NETWORK": entry["id"], "LOCKED": locked_text(lock), "RENAME": rename_text(lock), "FREE": free_text(lock),
        "CHECKER": lock["checker"], "SOUND": lock["sound"],
        "SEED_CHECK_RESULT": seed_check_line(state), "GUARDS": guards_text(Path(locked["submission_dir"])),
        "N": f"{n:,}", "B": f"{entry['B']:,}", "PER_INPUT": _num((entry["B"] - entry["E"]) / n),
    }
    part2 = fill(path.read_text(), values)
    stats = {"chars": len(part1) + len(part2), "tokens_estimate": (len(part1) + len(part2)) // CHARS_PER_TOKEN, "trimmed": [],
             "template": workflow.general_template(cfg), "lane": "open", "stage": name}
    return Prompt(part1, part2, stats)


# what a stage found ----------------------------------------------------------------------------
def seed_check_result(records: list[dict], k: int, entry: dict, session_note: str = "") -> dict:
    """The seed check's outcome from its round's records. Three outcomes, never to be confused:

    - `certified`: a scored proof was accepted and Lean finds the locked checker in it (the locked modules'
      text unchanged, and the checker's fingerprints equal to the lock's: core.open_lane.lock.same_checker).
      Its count is a checked result, zero included (a claim of 0 with its instance is a measurement that the
      checker certifies nothing there). With several, the one that finishes the second network cheapest.
    - `unverified`: a scored proof was accepted, but it could not be established that its checker is the
      locked one. It is reported with the reason and is not a measurement of how the locked checker transfers.
    - `no_result`: the session ended without an accepted scored proof (it ran out of time, nothing
      compiled, the submissions were rejected). That says nothing about what the checker certifies."""
    mine = [r for r in records if r.get("round") == k and r.get("stage") == "seed_check"]
    # cost-v4: B is E plus one forward pass per input; gamma weighs what is left uncertified, as on the run's network
    per_input = gamma_of(entry) * (entry["B"] - entry["E"]) / entry["n_inputs"]
    real = entry.get("real_correct") or 0
    best, unverified = None, []
    for r in mine:
        lock = r.get("lock") or {}
        if r.get("status") != "ok" or r.get("network") != entry["id"]:
            continue
        if not lock.get("intact") or lock.get("verified") is not True:
            why = lock.get("why") or ("the locked modules did not reach the service unchanged" if not lock.get("intact")
                                      else "the checker was not compared with the locked one")
            unverified.append({"record_id": r["record_id"], "certified": r["certified"], "length": r["length"], "why": why})
            continue
        total = r["length"] + max(0, real - r["certified"]) * per_input
        if best is None or total < best["finishing_total"]:
            best = {"outcome": "certified", "record_id": r["record_id"], "certified": r["certified"], "real_correct": real,
                    "length": r["length"], "B": entry["B"], "finishing_total": total, "ratio": entry["B"] / total,
                    "lock_intact": True, "lock_in_receipt": bool(lock.get("in_receipt")), "lock_verified": True,
                    "fingerprints": lock.get("fingerprints")}
    if best is not None:
        return best
    counts: dict[str, int] = {}
    for r in mine:
        counts[str(r.get("status"))] = counts.get(str(r.get("status")), 0) + 1
    what = ", ".join(f"{n} {s}" for s, n in sorted(counts.items())) or "no record"
    note = f"the session's records: {what}" + (f"; {session_note}" if session_note else "")
    if unverified:
        return {"outcome": "unverified", "real_correct": real, "B": entry["B"], "note": note, "accepted": unverified}
    reasons = [str(r.get("error"))[:200] for r in mine if r.get("error") and r.get("status") != "no_submission"]
    return {"outcome": "no_result", "real_correct": real, "B": entry["B"], "note": note, "reasons": reasons[:3]}


def scaling_result(records: list[dict], k: int) -> dict:
    mine = [r for r in records if r.get("round") == k and r.get("stage") == "scaling"]
    # `locked_checker`: whether Lean found the locked checker in the lemma's submission, so that the checker's
    # name in its statement is the locked checker (core.open_lane.lock.same_checker)
    # `beyond_offered`: the lemma uses what the run does not offer of the Lean project's library
    # (core.open_lane.offered); absent in a run without that rule
    lemmas = [{"record_id": r["record_id"], "theorem": r.get("theorem"), "statement": r.get("statement"),
               "locked_checker": bool((r.get("lock") or {}).get("intact")) and (r.get("lock") or {}).get("verified") is True,
               "why": (r.get("lock") or {}).get("why"),
               **({"beyond_offered": not r["offered"]["clean"]} if r.get("offered") else {}),
               **({"context_unverified": True} if (r.get("context") or {}).get("verified") is False else {})}
              for r in mine if r.get("status") == "lemma"]
    return {"lemmas": lemmas, "submissions": len([r for r in mine if r.get("status") != "no_submission"])}


def guards_text(submission: Path) -> str:
    """For the reader: what the Lean service's two checks said of the locked proof, from its receipt."""
    try:
        s = json.loads((submission / "receipt.json").read_text()).get("scoring") or {}
    except (OSError, ValueError):
        s = {}
    lines = []
    num = lambda key: f"{s[key]:,}" if isinstance(s.get(key), int) else None
    if num("description_size"):
        lines.append("- The size of the checker's code is limited. This one measures " + num("description_size") + " units"
                     + (f" of the {num('size_budget')} allowed" if num("size_budget") else "") + ". A unit holds close to "
                     "three bits" + (f", and this network's weights hold at least {num('weight_bits')} bits" if num("weight_bits") else "")
                     + ": the limit says how much of a copy would fit, not that there is none.")
    lb = s.get("last_bits") or {}
    if lb.get("runs") and isinstance(lb.get("least_share"), (int, float)):
        share = lb["least_share"]
        held = lb.get("holds_to")
        lines.append("- The checker was run again on copies of the network whose weights differ in their last bits (by 2^-20 and "
                     f"2^-16 of each weight). It certified at least {share:.0%} of its count on every copy"
                     + (f", and kept its count down to changes of 2^-{held}" if held else "") + ". So its count does not hang on "
                     "comparing the weights with exact stored values. That says nothing about stored values compared "
                     "with a tolerance.")
    else:
        lines.append("- The service's last-bits test (the checker run again on copies of the network whose weights differ in "
                     "their last bits) was not run on this proof: it was accepted before the test existed.")
    return "\n".join(lines)


def code_review_result(run: RunDir, k: int) -> dict:
    """The reader's answer, from the round's response: the verdict (the first word after the VERDICT
    heading, None when it is none of the three) and the sections FOUND and NOTES as the reader wrote them.
    Headings are read as `answer.sections` reads them: in bold too, and after text the session wrote
    before a tool call."""
    found = answer.sections(run.read(k, "attempt_0/response.md") or "", ("VERDICT", "FOUND", "NOTES"))
    word = answer.first_word(found.get("VERDICT", ""))
    return {"verdict": word if word in VERDICTS else None,
            "found": found.get("FOUND", "")[:6000], "notes": found.get("NOTES", "")[:3000]}


def code_review_line(state: dict) -> str:
    st = (state.get("stages") or {}).get("code_review")
    if not st:
        return ""
    res = st.get("result")
    if res is None:
        return f"the reading of the checker (round {st['round']}): not done yet"
    word = {"clean": "clean: the reader found no numbers of the network in the checker's code",
            "suspect": "SUSPECT: the reader found numbers of the network in the checker's code; read its answer before "
                       "relying on the score",
            "unclear": "unclear: the reader could not settle it; read its answer",
            None: "no verdict: the reader's answer does not say clean, suspect or unclear; read it"}[res.get("verdict")]
    return f"the reading of the checker (round {st['round']}, a language model's, an alarm and not a check): {word}"


def status_lines(run: RunDir) -> list[str]:
    """For the run's status: what followed the proof rounds, in a few lines; empty for a run without stages."""
    state = read_state(run)
    if state is None:
        return []
    locked = state.get("locked")
    if locked is None:
        return ["after the proof rounds: no proof could be locked; nothing followed"]
    lines = [f"after the proof rounds: locked {locked['record_id']} (cost of finishing {locked['ratio']:.3f} on {locked['network']})"]
    if "seed_check" in state["stages"]:
        lines.append("  " + seed_check_line(state))
    scaling = state["stages"].get("scaling")
    if scaling:
        res = scaling.get("result")
        lines.append(f"  the scaling question (round {scaling['round']}): " +
                     ("not asked yet" if res is None else f"{len(res['lemmas'])} lemma(s) accepted; the answer is the round's response"))
    if "code_review" in state["stages"]:
        lines.append("  " + code_review_line(state))
    return lines


def report_lines(run: RunDir) -> list[str]:
    """The report's section on what followed the proof rounds; empty for a run without stages."""
    state = read_state(run)
    if state is None:
        return []
    ended = state["proof_rounds_ended"]
    lines = ["## After the proof rounds", "", f"The proof rounds ended after round {ended['after_round']}: {ended['why']}.", ""]
    locked = state.get("locked")
    if locked is None:
        why = "; ".join(f"`{p['record_id']}`: {p['reason']}" for p in state["passed_over"]) or "the run has no scored proof"
        return lines + [f"No proof could be locked ({why}), so nothing followed.", ""]
    # what a proof counts: inputs, or cells on real inputs, where the number of right ones is an estimate
    config = getattr(run, "config", None)  # a run folder says which; anything else is read as a run on tokens
    real = config is not None and (config().get("open_lane") or {}).get("inputs") == "real"
    right = "right cells (estimated)" if real else "correct inputs"
    lines += [f"Locked: `{locked['record_id']}` on {locked['network']}, {locked['certified']:,} of {locked['real_correct']:,} {right} "
              f"certified at length {locked['length']:,} (B {locked['B']:,}; cost of finishing {locked['ratio']:.3f}). "
              f"Checker modules: {', '.join(locked['modules'])}.", ""]
    for p in state["passed_over"]:
        lines.append(f"- Passed over, though it finishes cheaper: `{p['record_id']}` (length {p['length']:,}): {p['reason']}")
    if state["passed_over"]:
        lines.append("")
    check = state["stages"].get("seed_check")
    if check:
        res = check.get("result")
        lines += ["### The seed check", ""]
        if res is None:
            lines += [f"Not run yet (round {check['round']}, on {check['network']}).", ""]
        elif res.get("outcome") == "certified":
            lines += ["| Network | Certified of correct | Length | B | Cost of finishing |", "| --- | --- | --- | --- | --- |",
                      f"| {locked['network']} (written for) | {locked['certified']:,} of {locked['real_correct']:,} | {locked['length']:,} | {locked['B']:,} | {locked['ratio']:.3f} |",
                      f"| {check['network']} (second seed, checker locked) | {res['certified']:,} of {res['real_correct']:,} | {res['length']:,} | {res['B']:,} | {res['ratio']:.3f} |",
                      "",
                      "The same checker on both: Lean reads the locked checker's kernel terms, the same graph and task and the "
                      "same soundness statement from the modules the service compiled for the second network. The locked "
                      "modules' text reached the service unchanged" + (", and the receipt's hashes say the same."
                                                                    if res.get("lock_in_receipt") else " by the pipeline's own comparison; the receipt carried no hashes of them."),
                      ""]
        elif res.get("outcome") == "unverified":
            lines += [f"Unverified on {check['network']}: a scored proof was accepted, but it could not be established that "
                      "its checker is the locked one. This is not a measurement of how the locked checker transfers.", ""]
            lines += [f"- `{a['record_id']}`: {a['certified']:,} certified at length {a['length']:,}; {a['why']}" for a in res["accepted"]]
            lines.append("")
        else:
            lines += [f"No accepted result on {check['network']}: {res.get('note')}. This is not a measurement of zero: "
                      "the session did not complete the check, so it does not say what the locked checker certifies there.", ""]
            lines += [f"- {reason}" for reason in res.get("reasons") or []]
            if res.get("reasons"):
                lines.append("")
    scaling = state["stages"].get("scaling")
    if scaling:
        res = scaling.get("result")
        lines += ["### The scaling question", ""]
        if res is None:
            lines += [f"Not asked yet (round {scaling['round']}).", ""]
        else:
            lines += [f"The agent's answer is round {scaling['round']}'s response (`round_{scaling['round']:03d}/attempt_0/response.md`). "
                      f"Lemmas accepted: {len(res['lemmas'])}. A lemma's statement is the agent's own: read it before relying on it. "
                      f"Where a statement names `{locked['checker']}`, that is the locked checker when the line says so: Lean found "
                      "the locked checker's kernel terms in the modules the service compiled for the lemma.", ""]
            lines += [f"- `{l['theorem']}`: {l['statement']} (" + ("the locked checker" if l.get("locked_checker") else
                      "NOT shown to be about the locked checker" + (f": {l['why']}" if l.get("why") else "")) +
                      ("; it uses what the run does not offer of the Lean project's library" if l.get("beyond_offered") else "") +
                      ("; its session's context was not verified, so it is not counted" if l.get("context_unverified") else "") + ")"
                      for l in res["lemmas"]]
            if res["lemmas"]:
                lines.append("")
    review = state["stages"].get("code_review")
    if review:
        res = review.get("result")
        lines += ["### The reading of the checker", ""]
        if res is None:
            lines += [f"Not done yet (round {review['round']}).", ""]
        else:
            lines += ["A session read the locked checker's code and was asked whether its count comes from what it computes "
                      "on the weights or from numbers of this network written into the code. The reader is a language model: "
                      "its answer is an alarm for a person, right or wrong, and changes no score. "
                      f"The whole answer is `round_{review['round']:03d}/attempt_0/response.md`.", "",
                      "**" + code_review_line(state).split("): ", 1)[1] + "**", ""]
            if res.get("found"):
                lines += ["What it found:", "", res["found"], ""]
            if res.get("notes"):
                lines += ["Its notes:", "", res["notes"], ""]
    return lines


# running them ----------------------------------------------------------------------------------
def run_stages(ctx, backend, check_entry: dict | None, why: str, run_round) -> None:
    """Run the stages still to do, in order. `run_round` is core.rounds.run_round; `ctx` the run's context."""
    cfg, run = ctx.cfg, ctx.run
    if not planned(cfg):
        return
    state = read_state(run) or begin(run, cfg, ctx.entries, check_entry, why)
    if state["locked"] is None:
        if not any(st.get("result") for st in state["stages"].values()):
            reasons = "; ".join(f"{p['record_id']}: {p['reason']}" for p in state["passed_over"]) or "the run has no scored proof"
            ctx.log(f"after the proof rounds: no proof to lock ({reasons}); the seed check and the scaling question are skipped")
        return
    locked = state["locked"]
    ctx.log(f"after the proof rounds: locked {locked['record_id']} ({locked['certified']:,} certified at length "
            f"{locked['length']:,}, a ratio of {locked['ratio']:.3f}); checker modules {', '.join(locked['modules'])}")
    for p in state["passed_over"]:
        ctx.log(f"  passed over {p['record_id']} (length {p['length']:,}): {p['reason']}")
    per_round = cfg["recipes_per_round"]
    for name in STAGES:
        st = state["stages"].get(name)
        if st is None or st.get("result") is not None:
            continue
        k = st["round"]
        entry = check_entry if name == "seed_check" else ctx.entries[0]
        saved = run.read(k, "prompt.json")
        fresh = saved is None and not run.round_done(k)
        spent = backend.exhausted(run.path) if hasattr(backend, "exhausted") and not run.round_done(k) else None
        if spent:  # auth api_key: the run's budget is spent; resume --budget-usd raises it and goes on
            ctx.log(f"{spent}; {name} (round {k}) is left for a resume with a higher budget")
            return
        if fresh and not backend.available((k - 1) * per_round):
            ctx.log(f"the {backend.name} backend has no more responses; {name} (round {k}) is left for a resume")
            return
        prompt = Prompt.from_json(saved) if saved is not None else neutral.shown_prompt(
            build_stage_prompt(cfg, ctx.folder, run, k, name, state, entry), neutral.of_run(cfg, [entry["id"]]))
        if saved is None:
            ctx.log(f"  {name}: prompt of about {prompt.stats['tokens_estimate']:,} tokens")
        stage_ctx = dataclasses.replace(ctx, entries=[entry])
        run_round(stage_ctx, k, backend, (k - 1) * per_round, 1, "agent", prompt=prompt)
        records = run.read_archive()
        if name == "seed_check":
            # how the session ended, where the backend says so (its last text, or a stop reason that is not an end)
            meta = run.read(k, "attempt_0/response_meta.json") or {}
            last = (run.read(k, "attempt_0/response.md") or "").strip()
            note = ("the session ran out of time" if last == "(the session ran out of time)" else
                    "the session reached its turn limit" if last == "(the session reached its turn limit)" else
                    f"the session stopped: {meta['stop_reason']}" if meta.get("stop_reason") not in (None, "end_turn") else "")
            st["result"] = seed_check_result(records, k, entry, note)
            ctx.log("  " + seed_check_line(state))
            if st["result"].get("outcome") == "certified" and not st["result"].get("lock_in_receipt"):
                ctx.log("  note: the receipt did not carry the locked modules' hashes; the lock rests on the pipeline's own comparison")
        elif name == "scaling":
            st["result"] = scaling_result(records, k)
            ctx.log(f"  scaling: {len(st['result']['lemmas'])} lemma(s) accepted")
        else:
            st["result"] = code_review_result(run, k)
            ctx.log("  " + code_review_line(state))
        write_state(run, state)
