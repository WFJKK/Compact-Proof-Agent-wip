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

A free run has other agents after its proof agent (core.open_lane.roles), and they take their place here:

- wrongness (`open_lane.wrongness: n`): n rounds of an agent that proves inputs wrong, on what the best proof
  of correct inputs left open. Before the lock: its sessions go on from the run's workspace.
- supervisor (`open_lane.supervisor: true`): one session of a fresh agent that reads the run's record, reviews
  it and tries one better idea. Before the lock, so that a proof of its own can be the one locked.
- cost (`open_lane.cost: true`): one session on the locked proof: how the checker's cost grows with the sizes,
  counted in Python and proved in Lean as one theorem.

The order is wrongness, supervisor, the lock, then seed_check, scaling, cost, code_review. In a run with a
session before the lock, the lock is taken when those sessions are done; otherwise when the proof rounds end.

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
from . import answer, covered, neutral, roles, workflow
from .session import Session

PRE = roles.PRE  # the agents before the lock: wrongness, supervisor
LOCKED = ("seed_check", "scaling", "cost", "code_review")  # the sessions on the locked proof
STAGES = PRE + LOCKED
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


def rounds_planned(cfg: dict, name: str) -> int:
    """How many rounds a stage takes: the wrongness rounds and the supervisor's as many as the run says (true for
    the supervisor: one), every other one."""
    asked = (cfg.get("open_lane") or {}).get(name)
    if name == roles.WRONGNESS:
        return int(asked or 0)
    if name == roles.SUPERVISOR and isinstance(asked, int) and not isinstance(asked, bool):
        return max(1, asked)
    return 1


def rounds_of(st: dict) -> list[int]:
    return list(st.get("rounds") or [st["round"]])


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


def choose_lock(run: RunDir, records: list[dict], entry: dict, lean_project: Path,
                with_supervisor: bool = False) -> tuple[dict | None, dict | None, list[dict]]:
    """The proof to lock: the best scored proof that can be locked (with_supervisor: the supervisor's proofs of
    correct inputs among them). Returns its lock, its record, and the better proofs passed over with the reason
    each could not be locked. A proof Lean could not be asked about is not passed over: the run halts there,
    with nothing decided, and can be resumed."""
    passed = []
    for r in (roles.right_proofs(records, entry) if with_supervisor else scored_proofs(records, entry)):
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
    names = [name for name in planned(cfg) if not (name == "seed_check" and check_entry is None)]
    if len(entries) == 1 and any(name in PRE for name in names):
        state["lock"] = "pending"  # taken when the agents before it are done (take_lock)
    elif len(entries) == 1:
        take_lock(run, cfg, entries[0], state, records)
    k = state["proof_rounds_ended"]["after_round"]
    for name in names:
        n = rounds_planned(cfg, name)
        state["stages"][name] = {"round": k + 1, "result": None}
        if name == roles.WRONGNESS or n > 1:  # a stage of several rounds (a supervisor with more than one)
            state["stages"][name]["rounds"] = list(range(k + 1, k + 1 + n))
        k += n
        if name == "seed_check":
            state["stages"][name]["network"] = check_entry["id"]
    write_state(run, state)
    return state


def take_lock(run: RunDir, cfg: dict, entry: dict, state: dict, records: list[dict]) -> None:
    """Fix which proof is locked: the best scored proof of correct inputs that can be locked. In a run with
    agents before the lock, the supervisor's proofs are among those it is chosen from."""
    pre = state.get("lock") == "pending"
    lock, record, passed = choose_lock(run, records, entry, lean_project_of(cfg), with_supervisor=pre)
    state["passed_over"] = passed
    if pre:
        state["lock"] = "taken"
    if lock is None:
        return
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
        **({"by": record["stage"]} if record.get("stage") else {}),
    }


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
    if name in roles.PRE or name == roles.COST:  # an agent of a free run with a template of its own (core.open_lane.roles)
        return TEMPLATES / f"{roles.TEMPLATE[name]}.md"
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
    later = workflow.is_free(cfg) and name in (roles.COST, roles.CODE_REVIEW)
    if later:  # a free run: the model, what a proof is and the tools, in the proof agent's own words
        part1 = roles.later_part1(cfg, folder, entry, [r for r in run.read_archive() if r["round"] < k], name)
    else:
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
    text = path.read_text()
    if later:
        from . import free_prompt

        if name == roles.COST:
            try:
                receipt = json.loads((Path(locked["submission_dir"]) / "receipt.json").read_text())
            except (OSError, ValueError):
                receipt = {}
            values.update(roles.cost_values(cfg, folder, entry, locked, lock, receipt))
        else:
            text = roles.review_text(text)
        _, part2_t = roles.template(roles.LATER)
        part2 = fill(part2_t, {"STAGE_TEXT": fill(text, values).rstrip(), "BUDGETS": free_prompt.budgets(cfg)})
    else:
        part2 = fill(text, values)
    stats = {"chars": len(part1) + len(part2), "tokens_estimate": (len(part1) + len(part2)) // CHARS_PER_TOKEN, "trimmed": [],
             "template": roles.LATER if later else workflow.general_template(cfg), "lane": "open", "stage": name}
    return Prompt(part1, part2, stats)


def build_role_prompt(cfg: dict, folder, run: RunDir, k: int, name: str, state: dict, entry: dict) -> Prompt:
    """The prompt of a session before the lock (a wrongness round, a round of the supervisor), which opens its
    session."""
    verdict = (state.get("covered") or {}).get("verdict")
    try:
        if name == roles.WRONGNESS:
            return roles.build_wrongness(cfg, folder, [entry], run, k, rounds_of(state["stages"][name]), verdict)
        return roles.build_supervisor(cfg, folder, [entry], run, k, state, verdict, rounds_of(state["stages"][name]),
                                      (state.get("covered_wrong") or {}).get("verdict"))
    except roles.RoleError as exc:
        raise StageError(str(exc))


# what the agents before the lock found -----------------------------------------------------------
def covered_verdict(cfg: dict, folder, run: RunDir, entry: dict, records: list[dict], state: dict, log=None) -> None:
    """The pipeline's check of the covered function saved with the best proof of correct inputs so far
    (core.open_lane.covered), kept in the state with the proof it is of; made again when a better proof comes."""
    best = roles.right_proofs(records, entry)
    if not best:
        state["covered"] = None
        return
    if (state.get("covered") or {}).get("record_id") == best[0]["record_id"]:
        return
    sub = submission_dir(run, best[0])
    verdict = covered.checked(cfg, folder, entry, sub, best[0]["certified"], sub.parent.parent / "py", run_path=run.path)
    state["covered"] = {"record_id": best[0]["record_id"], "verdict": verdict}
    if log:
        log(f"  {best[0]['record_id']}: " + covered.line(verdict, "cell" if folder.task.ENCODING == "real" else "input"))


def covered_wrong_verdict(cfg: dict, folder, run: RunDir, entry: dict, records: list[dict], state: dict, log=None) -> None:
    """The same check for the function saved with the proof of the most wrong inputs so far (covered_wrong.py),
    kept in the state with the proof it is of; made again when a proof of more wrong inputs comes. With both
    verdicts the inputs no proof settles are available as code: those neither function marks."""
    best = roles.wrong_proofs(records, entry)
    if not best:
        state["covered_wrong"] = None
        return
    if (state.get("covered_wrong") or {}).get("record_id") == best[0]["record_id"]:
        return
    sub = submission_dir(run, best[0])
    verdict = covered.checked(cfg, folder, entry, sub, best[0]["certified"], sub.parent.parent / "py", run_path=run.path, wrong=True)
    state["covered_wrong"] = {"record_id": best[0]["record_id"], "verdict": verdict}
    if log:
        log(f"  {best[0]['record_id']}: " + covered.line(verdict, "cell" if folder.task.ENCODING == "real" else "input"))


def wrongness_result(cfg: dict, entry: dict, records: list[dict], rounds: list[int]) -> dict:
    mine = [r for r in records if r.get("round") in rounds and r.get("stage") == roles.WRONGNESS]
    ev = roles.wrong_evaluator(cfg, entry, [r for r in records if r["round"] < min(rounds)])
    best = None
    for r in roles.wrong_proofs(mine, entry):
        a = roles.wrong_arithmetic(ev, r["certified"], r["length"])
        if best is None or a["finishing_cost"] < best["finishing_cost"]:
            best = {"record_id": r["record_id"], "wrong": r["certified"], "length": r["length"],
                    "finishing_cost": a["finishing_cost"], "score": a["score"]}
    most = roles.wrong_proofs(mine, entry)
    return {"rounds": rounds, "submissions": len([r for r in mine if r.get("status") != "no_submission"]),
            "scored": len(most), "T": ev["T"], "C": ev["C"], "R": ev["R"], "K_w": ev["K_w"], "best": best,
            "most_wrong": most[0]["certified"] if most else 0,
            # on real inputs the counts are of cells, and K_w an estimate no count of wrong cells reaches
            "units": roles.units(cfg)[1], "estimate": roles.units(cfg)[0] == "cell"}


def supervisor_result(cfg: dict, run: RunDir, entry: dict, records: list[dict], rounds: list[int]) -> dict:
    """What the supervisor's rounds left: its scored proofs, and the four sections of its answer (of its last
    round that gave them)."""
    headings = ("REVIEW", "IDEA", "RESULT", "OPEN")
    mine = [r for r in records if r.get("round") in rounds and r.get("stage") == roles.SUPERVISOR]
    said = {}
    for k in reversed(rounds):
        said = answer.sections(run.read(k, "attempt_0/response.md") or "", headings)
        if any(said.get(h) for h in headings):
            break
    scored = [{"record_id": r["record_id"], "claim": r.get("claim") or "right", "count": r["certified"], "length": r["length"]}
              for r in mine if r.get("status") == "ok"]
    before = [r for r in records if r["round"] < min(rounds)]
    own = roles.right_proofs(mine, entry)
    was = roles.right_proofs(before, entry)
    better = bool(own) and (not was or finishing_total(own[0], entry, records) < finishing_total(was[0], entry, records))
    return {"submissions": len([r for r in mine if r.get("status") != "no_submission"]), "scored": scored,
            "better_than_the_run": better, **({"rounds": rounds} if len(rounds) > 1 else {}),
            **{key.lower(): said.get(key, "")[:4000] for key in headings}}


def cost_result(cfg: dict, folder, run: RunDir, entry: dict, records: list[dict], k: int, locked: dict) -> dict:
    """What the cost round left: its lemmas (as the scaling question's), whether py/cost_formula.py returns the
    locked proof's bill at this network's sizes, and the sections of its answer."""
    out = scaling_result([{**r, "stage": "scaling"} if r.get("stage") == roles.COST else r for r in records], k)
    try:
        sub = Path(locked["submission_dir"])
        scored = (json.loads((sub / "manifest.json").read_text()).get("scored") or {})
        bill = int((json.loads((sub / "receipt.json").read_text()).get("scoring") or {}).get("bill"))
        out["formula"] = roles.cost_formula_check(cfg, folder, entry, run.round_path(k) / "attempt_0" / "open_lane" / "py",
                                                  bill, scored.get("plan"), run_path=run.path)
    except (OSError, ValueError, TypeError) as exc:
        out["formula"] = {"status": "failed", "agrees": False, "why": f"the locked proof's bill could not be read ({exc})"}
    said = answer.sections(run.read(k, "attempt_0/response.md") or "", ("STEPS", "THEOREM", "VERDICT", "ASSUMPTIONS"))
    out.update({key.lower(): said.get(key, "")[:3000] for key in ("STEPS", "THEOREM", "VERDICT", "ASSUMPTIONS")})
    return out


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


def wrongness_line(state: dict) -> str:
    st = (state.get("stages") or {}).get(roles.WRONGNESS)
    if not st:
        return ""
    res, rounds = st.get("result"), rounds_of(st)
    where = f"rounds {rounds[0]} to {rounds[-1]}" if len(rounds) > 1 else f"round {rounds[0]}"
    many = (res or {}).get("units", "inputs")
    if res is None:
        return f"proofs of wrong {many} ({where}): not done yet"
    if not res["best"]:
        return (f"proofs of wrong {many} ({where}): none scored ({res['submissions']} submission(s)); the accuracy has no "
                "certified upper bound")
    T, W = res["T"], res["most_wrong"]
    against = (f"against about {res['K_w']:,} by the sampled accuracy" if res.get("estimate") else
               f"of the {res['K_w']:,} there are by the reference count")
    return (f"proofs of wrong {many} ({where}): {res['scored']} scored; the most wrong {many} certified {W:,} {against}, "
            f"so the accuracy is at most {100 * (1 - W / T):.4f}%; the best score on the rest {res['best']['score']:.3f}")


def supervisor_line(state: dict) -> str:
    st = (state.get("stages") or {}).get(roles.SUPERVISOR)
    if not st:
        return ""
    res, rounds = st.get("result"), rounds_of(st)
    where = f"rounds {rounds[0]} to {rounds[-1]}" if len(rounds) > 1 else f"round {rounds[0]}"
    if res is None:
        return f"the supervisor ({where}): not done yet"
    scored = res["scored"]
    said = (f"{len(scored)} scored proof(s) of its own" + (", one of them better than the run's best" if res["better_than_the_run"] else "")
            if scored else "no scored proof of its own")
    return f"the supervisor ({where}): {said}; its review is the round's response"


def cost_line(state: dict) -> str:
    st = (state.get("stages") or {}).get(roles.COST)
    if not st:
        return ""
    res = st.get("result")
    if res is None:
        return f"the cost at every size (round {st['round']}): not done yet"
    f = res.get("formula") or {}
    formula = ("its Python count returns the proof's bill at this network's sizes" if f.get("agrees") else
               "its Python count is not confirmed: " + (f.get("why") or "not checked"))
    proved = [l for l in res["lemmas"] if l.get("locked_checker")]
    return (f"the cost at every size (round {st['round']}): {len(res['lemmas'])} lemma(s) accepted, {len(proved)} of them about "
            f"the locked checker; {formula}")


def status_lines(run: RunDir) -> list[str]:
    """For the run's status: what followed the proof rounds, in a few lines; empty for a run without stages."""
    state = read_state(run)
    if state is None:
        return []
    locked = state.get("locked")
    before = [line for line in (wrongness_line(state), supervisor_line(state)) if line]
    if state.get("lock") == "pending":
        return ["after the proof rounds, before the lock:"] + ["  " + line for line in before]
    if locked is None:
        return ["after the proof rounds: no proof could be locked" + ("" if before else "; nothing followed")] + ["  " + line for line in before]
    lines = [f"after the proof rounds: locked {locked['record_id']} (cost of finishing {locked['ratio']:.3f} on {locked['network']})"
             + (f", the {locked['by']}'s" if locked.get("by") else "")]
    lines += ["  " + line for line in before]
    if state.get("covered") and (state["covered"].get("record_id") == locked["record_id"]):
        lines.append("  " + covered.line(state["covered"].get("verdict")))
    if roles.COST in state["stages"]:
        lines.append("  " + cost_line(state))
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


def before_lock_report(state: dict) -> list[str]:
    """The report on the agents before the lock: the proofs of wrong inputs with the range of accuracy they
    leave, and the supervisor's review and proofs."""
    lines: list[str] = []
    wrong = state["stages"].get(roles.WRONGNESS)
    if wrong:
        res, rounds = wrong.get("result"), rounds_of(wrong)
        many = (res or {}).get("units", "inputs")
        lines += [f"### Proofs of wrong {many}", ""]
        if res is None:
            lines += [f"Not done yet (rounds {rounds[0]} to {rounds[-1]}).", ""]
        else:
            T, C, W = res["T"], res["C"], res["most_wrong"]
            reference = (f"By the sampled accuracy about {res['K_w']:,} {many}' worth of the probability is wrong; a cell that "
                         "the network's errors cut through can be proved neither right nor wrong." if res.get("estimate") else
                         f"By the reference count {res['K_w']:,} {many} are wrong.")
            lines += [f"An agent had {len(rounds)} round(s) to prove {many} wrong, on the {res['R']:,} {many} the best proof of "
                      f"correct {many} (C = {C:,} of T = {T:,}) left open. {reference}", ""]
            if res["best"]:
                share = "of that estimate" if res.get("estimate") else "of the wrong ones"
                lines += [f"- Wrong {many} certified: {W:,} ({100 * W / max(1, res['K_w']):.2f}% {share}).",
                          f"- Accuracy certified: between {100 * C / T:.4f}% and {100 * (1 - W / T):.4f}% (C / T and 1 - W / T).",
                          f"- Best proof on the rest: `{res['best']['record_id']}`, {res['best']['wrong']:,} wrong at length "
                          f"{res['best']['length']:,}, a score of {res['best']['score']:.3f} against brute force on the rest."]
                if state.get("covered_wrong"):  # which inputs, by the agent's own function (Python, checked, not proved)
                    lines.append(f"- Which inputs the proof of the most wrong inputs (`{state['covered_wrong']['record_id']}`) proves "
                                 "wrong, by the function saved with it (never part of a score): "
                                 + covered.line(state["covered_wrong"].get("verdict")) + ".")
                lines.append("")
            else:
                lines += [f"No proof of wrong inputs was scored ({res['submissions']} submission(s)): the accuracy is certified from "
                          f"below only, at {100 * C / T:.4f}%.", ""]
    sup = state["stages"].get(roles.SUPERVISOR)
    if sup:
        res, sup_rounds = sup.get("result"), rounds_of(sup)
        lines += ["### The supervisor", ""]
        if res is None:
            lines += [f"Not done yet (round {sup['round']}).", ""]
        else:
            if len(sup_rounds) > 1:
                lines += [f"A fresh agent read the run's record, reviewed it and, in {len(sup_rounds)} rounds, worked on what the run "
                          "left open: a better proof of correct inputs first, then the inputs no proof settles, from either side. "
                          "Its proofs are scored like any other and listed here, apart from the run's. Its answers are "
                          + " and ".join(f"`round_{k:03d}/attempt_0/response.md`" for k in sup_rounds) + ".", ""]
            else:
                lines += [f"A fresh agent read the run's record, reviewed it and tried one idea of its own. Its proofs are scored "
                          f"like any other and listed here, apart from the run's. The whole answer is "
                          f"`round_{sup['round']:03d}/attempt_0/response.md`.", ""]
            lines += [f"- Its proof `{p['record_id']}`: {p['count']:,} {'wrong' if p['claim'] == 'wrong' else 'correct'} inputs at length "
                      f"{p['length']:,}" for p in res["scored"]] or ["- It submitted no scored proof."]
            if res["better_than_the_run"]:
                lines.append("- Its best proof of correct inputs finishes cheaper than the run's own best.")
            lines.append("")
            for key, title in (("review", "Its review"), ("idea", "Its idea"), ("result", "Its result"), ("open", "What it leaves open")):
                if res.get(key):
                    lines += [f"{title}:", "", res[key], ""]
    return lines


def report_lines(run: RunDir) -> list[str]:
    """The report's section on what followed the proof rounds; empty for a run without stages."""
    state = read_state(run)
    if state is None:
        return []
    ended = state["proof_rounds_ended"]
    lines = ["## After the proof rounds", "", f"The proof rounds ended after round {ended['after_round']}: {ended['why']}.", ""]
    locked = state.get("locked")
    lines += before_lock_report(state)
    if state.get("lock") == "pending":
        return lines + ["The best proof is locked when the sessions above are done.", ""]
    if locked is None:
        why = "; ".join(f"`{p['record_id']}`: {p['reason']}" for p in state["passed_over"]) or "the run has no scored proof"
        return lines + [f"No proof could be locked ({why}), so no session on a locked proof followed.", ""]
    # what a proof counts: inputs, or cells on real inputs, where the number of right ones is an estimate
    config = getattr(run, "config", None)  # a run folder says which; anything else is read as a run on tokens
    real = config is not None and (config().get("open_lane") or {}).get("inputs") == "real"
    right = "right cells (estimated)" if real else "correct inputs"
    lines += [f"Locked: `{locked['record_id']}` on {locked['network']}" + (f" (the {locked['by']}'s proof)" if locked.get("by") else "")
              + f", {locked['certified']:,} of {locked['real_correct']:,} {right} "
              f"certified at length {locked['length']:,} (B {locked['B']:,}; cost of finishing {locked['ratio']:.3f}). "
              f"Checker modules: {', '.join(locked['modules'])}.", ""]
    if state.get("covered") and state["covered"].get("record_id") == locked["record_id"]:
        lines += ["Which inputs it certifies, by the function saved with it (never part of a score): "
                  + covered.line(state["covered"].get("verdict"), "cell" if real else "input") + ".", ""]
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
    cost = state["stages"].get(roles.COST)
    if cost:
        res = cost.get("result")
        lines += ["### The cost at every size", ""]
        if res is None:
            lines += [f"Not done yet (round {cost['round']}).", ""]
        else:
            f = res.get("formula") or {}
            lines += [f"A session counted the locked checker's operations in the sizes of the network and was asked for one theorem: "
                      f"its bill is at most a constant times the leading term. Never scored. The whole answer is "
                      f"`round_{cost['round']:03d}/attempt_0/response.md`.", "",
                      "- The count in Python (`py/cost_formula.py`): " + (
                          f"returns the proof's bill, {f.get('bill'):,}, at this network's sizes." if f.get("agrees") else
                          "NOT confirmed: " + (f.get("why") or "not checked") + ".")]
            lines += [f"- Lemma `{l['theorem']}`: {l['statement']} (" + ("about the locked checker" if l.get("locked_checker") else
                      "NOT shown to be about the locked checker" + (f": {l['why']}" if l.get("why") else "")) + ")"
                      for l in res["lemmas"]] or ["- No lemma was accepted: the growth is the session's count, not a theorem."]
            lines.append("")
            for key, title in (("verdict", "Its verdict against brute force"), ("steps", "Its steps"), ("assumptions", "Its assumptions")):
                if res.get(key):
                    lines += [f"{title}:", "", res[key], ""]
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
    per_round = cfg["recipes_per_round"]
    # the agents before the lock (a free run's wrongness rounds and its supervisor): each round a session that goes
    # on from the run's workspace, on the run's own network
    for name in PRE if len(ctx.entries) == 1 else ():  # as the lock: for a run on one network
        st = state["stages"].get(name)
        if st is None or st.get("result") is not None:
            continue
        entry = ctx.entries[0]
        for k in rounds_of(st):
            if run.round_done(k):
                continue
            saved = run.read(k, "prompt.json")
            spent = backend.exhausted(run.path) if hasattr(backend, "exhausted") else None
            if spent:
                ctx.log(f"{spent}; {name} (round {k}) is left for a resume with a higher budget")
                return
            if saved is None and not backend.available((k - 1) * per_round):
                ctx.log(f"the {backend.name} backend has no more responses; {name} (round {k}) is left for a resume")
                return
            if saved is None:
                # which inputs the best proof certifies, as its own function says and the pipeline checks; before a
                # round of the supervisor, also which the proof of the most wrong inputs proves wrong
                covered_verdict(cfg, ctx.folder, run, entry, run.read_archive(), state, ctx.log)
                if name == roles.SUPERVISOR:
                    covered_wrong_verdict(cfg, ctx.folder, run, entry, run.read_archive(), state, ctx.log)
                write_state(run, state)
                prompt = neutral.shown_prompt(build_role_prompt(cfg, ctx.folder, run, k, name, state, entry),
                                              neutral.of_run(cfg, [entry["id"]]))
                ctx.log(f"  {name}: prompt of about {prompt.stats['tokens_estimate']:,} tokens")
            else:
                prompt = Prompt.from_json(saved)
            run_round(ctx, k, backend, (k - 1) * per_round, 1, "agent", prompt=prompt)
        records = run.read_archive()
        if name == roles.WRONGNESS:
            st["result"] = wrongness_result(cfg, entry, records, rounds_of(st))
            ctx.log("  " + wrongness_line(state))
        else:
            st["result"] = supervisor_result(cfg, run, entry, records, rounds_of(st))
            ctx.log("  " + supervisor_line(state))
        write_state(run, state)
    if state.get("lock") == "pending":  # the agents before the lock are done: the best proof, theirs included
        records = run.read_archive()
        take_lock(run, cfg, ctx.entries[0], state, records)
        covered_verdict(cfg, ctx.folder, run, ctx.entries[0], records, state, ctx.log)
        covered_wrong_verdict(cfg, ctx.folder, run, ctx.entries[0], records, state, ctx.log)
        write_state(run, state)
    if state["locked"] is None:
        if not any(st.get("result") for name, st in state["stages"].items() if name in LOCKED):
            reasons = "; ".join(f"{p['record_id']}: {p['reason']}" for p in state["passed_over"]) or "the run has no scored proof"
            ctx.log(f"after the proof rounds: no proof to lock ({reasons}); the sessions on a locked proof are skipped")
        return
    locked = state["locked"]
    ctx.log(f"after the proof rounds: locked {locked['record_id']} ({locked['certified']:,} certified at length "
            f"{locked['length']:,}, a ratio of {locked['ratio']:.3f}); checker modules {', '.join(locked['modules'])}")
    for p in state["passed_over"]:
        ctx.log(f"  passed over {p['record_id']} (length {p['length']:,}): {p['reason']}")
    for name in LOCKED:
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
        elif name == roles.COST:
            st["result"] = cost_result(cfg, ctx.folder, run, entry, records, k, locked)
            ctx.log("  " + cost_line(state))
        else:
            st["result"] = code_review_result(run, k)
            ctx.log("  " + code_review_line(state))
        write_state(run, state)
