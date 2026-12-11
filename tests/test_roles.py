"""The agents after a free run's proof agent (core/open_lane/roles.py, core/open_lane/stages.py): the wrongness
rounds, the supervisor, the lock after them, the cost round and the code review.

What is tested here: the setting and what it needs, the blocks every agent's prompt shares with the proof agent's,
the arithmetic of a proof of wrong inputs, the run's record as the supervisor reads it, and a whole free run on
stand-ins for Lean and its service, from the proof round to the report: which session comes when, what each is
sent and may submit, when the lock is taken, and what the report says."""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest
import yaml

from core import loop
from core.inputs import all_inputs
from core.model_folder import load_model_folder
from core.open_lane import backends, covered, record, roles, stages, workflow
from core.open_lane import surface as surfaces
from core.open_lane.session import Session, ToolError
from core.run_config import RunConfigError, load_run_config, resolve
from core.zoo import correct_mask
from tests import test_open_lane_compiled as compiled
from tests.test_free_workflow import FREE_RUNS, _cfg, _load, _stand_ins  # noqa: F401 (the stand-in surface)
from tests.test_open_lane_compiled import COL, NA, SCORED, compiled_run, tool_log
from tests.test_stages import A, call
from core.util import REPO_ROOT

NET = "rnn2nd_tiny-v4-s0"  # a token network that answers 24 of its 64 inputs correctly
NN = "N_rnn2nd_tiny_v4_s0"
RIGHT, WRONG = 20, 30  # what the stand-in service's runs count: correct inputs, and wrong ones
SPEC_WRONG = "-- a stand-in for SpecWrong.lean\ndef numWrong := 0\n"


# the setting -----------------------------------------------------------------------------------------------
def test_the_agents_after_the_proof_agent_are_settings_of_a_free_run(tmp_path):
    cfg = _load(tmp_path, _cfg(tmp_path))
    assert (cfg["open_lane"]["wrongness"], cfg["open_lane"]["supervisor"], cfg["open_lane"]["cost"]) == (0, False, False)
    assert stages.planned(cfg) == [] or set(stages.planned(cfg)) <= {"code_review", "scaling", "seed_check"}
    full = _load(tmp_path, _cfg(tmp_path, wrongness=2, supervisor=True, cost=True, code_review=True, scaling=False))
    assert stages.planned(full) == ["wrongness", "supervisor", "cost", "code_review"]
    assert stages.STAGES == ("wrongness", "supervisor", "seed_check", "scaling", "cost", "code_review")
    assert [stages.rounds_planned(full, name) for name in stages.planned(full)] == [2, 1, 1, 1]
    # the supervisor may have more rounds than one (8 December 2026): a number in place of true
    two = _load(tmp_path, _cfg(tmp_path, wrongness=2, supervisor=2, cost=True, code_review=True, scaling=False))
    assert [stages.rounds_planned(two, name) for name in stages.planned(two)] == [2, 2, 1, 1]
    for bad, said in (({"wrongness": -1}, "whole number of rounds"), ({"wrongness": True}, "whole number of rounds"),
                      ({"supervisor": "yes"}, "open_lane.supervisor must be true or false"),
                      ({"supervisor": -1}, "open_lane.supervisor must be true or false, or a whole number of rounds"),
                      ({"cost": 1}, "open_lane.cost must be true or false")):
        with pytest.raises(RunConfigError, match=said):
            _load(tmp_path, _cfg(tmp_path, **bad))
    with pytest.raises(RunConfigError, match="open_lane.supervisor is for a free run"):
        _load(tmp_path, _cfg(tmp_path, workflow_mode="python_then_lean", discovery_rounds=1, neutral_names=False, supervisor=True))
    # on a network that reads real numbers too, where the count is of cells (the Lean service's policy v25)
    real = _load(tmp_path, _cfg(tmp_path, "tests/rnn2nd_real_tiny", wrongness=1))
    assert real["open_lane"]["wrongness"] == 1 and surfaces.wrong_spec(real["open_lane"]) == surfaces.WRONG_SPEC_REAL
    # the prepared free runs: wrongness, the supervisor and the cost round on all four
    for name in FREE_RUNS:
        ol = load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml")["open_lane"]
        assert ol["wrongness"] == 2 and ol["supervisor"] == 2 and ol["cost"] is True and ol["code_review"] is True
    # a run that may prove inputs wrong is shown what a wrong answer is; another is not
    assert surfaces.WRONG_SPEC in surfaces.of_run(full)["files"] and surfaces.WRONG_SPEC not in surfaces.of_run(cfg)["files"]


# the prompts' shared blocks --------------------------------------------------------------------------------
def test_every_agents_prompt_takes_the_model_and_the_tools_from_the_proof_agents_template():
    b = roles.free_blocks()
    assert b["GOAL"].startswith("GOAL\nFind a mechanistic property") and b["MODEL"].startswith("MODEL AND LABELED INPUTS\nNetwork: {NETWORK_ID}.")
    assert b["TOOLS"].startswith("TOOLS AND WORKSPACE\nrun_python:") and b["TOOLS"].endswith("{CHECKER_REFERENCES}")
    assert b["CLOSING"].startswith("Use Python or Lean in whatever order") and b["CLOSING"].endswith("next question worth testing.")
    for role in (roles.WRONGNESS, roles.SUPERVISOR):
        part1, part2 = roles.template(roles.TEMPLATE[role])
        assert b["MODEL"] in part1 and b["TOOLS"] in part1 and "{MODEL_BLOCK}" not in part1 and "{TOOLS_BLOCK}" not in part1
    w1, w2 = roles.template(roles.TEMPLATE[roles.WRONGNESS])
    assert w1.startswith("REMAINING SPACE\nThe best proof of correct {UNITS} certifies C = {C} of T = {T}.")
    assert "F_w = L_w + γ × c × max(0, R − W)" in w1 and "Score = c × R / best F_w" in w1 and b["CLOSING"] in w1
    assert b["GOAL"] not in w1 and b["WHAT"] not in w1  # its own goal and its own statement
    s1, s2 = roles.template(roles.TEMPLATE[roles.SUPERVISOR])
    assert s1.startswith("GOAL\nYou supervise a finished research run on this network.") and "read_file also reads Run/." in s1
    assert "Score" not in s1 and "F = L" not in s1 and b["CLOSING"] not in s1  # no score formula in its message
    assert s1.rstrip().endswith("OPEN: what the next researcher should test.") and s2.startswith("{OWN_ROUNDS}Rounds of the run: {ROUND_SUMMARY}")
    # the sentences on the libraries reach the proof agent and the wrongness agent (the closing paragraph) and the
    # supervisor (its third step), and no other agent
    assert "{LIBRARY_USE}" in b["CLOSING"] and "{TRY_ORDER}{LIBRARY_USE}" in roles.template(roles.TEMPLATE[roles.SUPERVISOR])[0]
    assert "{LIBRARY_USE}" in roles.template(roles.TEMPLATE[roles.WRONGNESS])[0] and "{LIBRARY_USE}" not in "".join(roles.template(roles.LATER))
    # the supervisor alone is told that inspiration may also come from MechLib, at the end of its second step
    sup = roles.template(roles.TEMPLATE[roles.SUPERVISOR])[0]
    assert "what would show you are wrong.{LIBRARY_IDEAS}\n3. Try it." in sup
    assert all("{LIBRARY_IDEAS}" not in "".join(roles.template(t)) for t in (roles.TEMPLATE[roles.WRONGNESS], roles.LATER))
    assert "{LIBRARY_IDEAS}" not in (roles.TEMPLATES / f"{roles.TEMPLATE[roles.COST]}.md").read_text()
    l1, l2 = roles.template(roles.LATER)
    assert l1.startswith(b["MODEL"]) and l1.rstrip().endswith(b["TOOLS"]) and "{STAGE_TEXT}" in l2
    # each agent has a system message of its own, and the supervisor's is the text that was approved
    assert set(roles.SYSTEM_PROMPTS) == set(roles.ROLES)
    assert roles.SYSTEM_PROMPTS[roles.SUPERVISOR].startswith("You are a senior mathematical mechanistic interpretability researcher. You supervise")
    assert "upper bound on its accuracy" in roles.SYSTEM_PROMPTS[roles.WRONGNESS]
    # the code review's text, for a reader who did not write the proof
    text = roles.review_text((REPO_ROOT / "core" / "agent" / "prompts" / "open_lane_code_review.md").read_text())
    assert "The best of its scored proofs" in text and "raising a score" not in text and "your scored proofs" not in text


def test_a_run_on_real_inputs_proves_cells_wrong(tmp_path):
    """On a network that reads real numbers the wrongness rounds count cells wrong at every point (the Lean
    service's policy v25, CompactCheck/SpecWrongReal.lean): the run shows that file in place of SpecWrong.lean, and
    the wrongness agent's prompt states the claim on cells, under the table of cut-point bounds, with K_w as the
    estimate it is there."""
    from core.agent.build_prompt import fill

    cfg = _load(tmp_path, _cfg(tmp_path, "tests/rnn2nd_real_tiny", wrongness=2, supervisor=2))
    ol = cfg["open_lane"]
    assert surfaces.wrong_inputs(ol) and surfaces.wrong_spec(ol) == surfaces.WRONG_SPEC_REAL
    (Path(ol["lean_project"]) / surfaces.WRONG_SPEC_REAL).write_text("-- a stand-in for SpecWrongReal.lean\n")
    files = surfaces.of_run(cfg)["files"]
    assert surfaces.WRONG_SPEC_REAL in files and surfaces.WRONG_SPEC not in files
    folder = load_model_folder(resolve(cfg["model"]))
    entry = loop.select_networks(folder, cfg)[0]
    T, K = int(entry["n_inputs"]), int(entry["real_correct"])
    right = {"record_id": "x/r001/a0/n/open000", "round": 1, "attempt": 0, "submission": 0, "lane": "open", "status": "ok",
             "network": entry["id"], "certified": 100, "length": 5000}
    values, ev = roles.wrongness_values(cfg, folder, entry, [right], None)
    assert (ev["C"], ev["R"], ev["K_w"]) == (100, T - 100, T - K)
    part1_t, _ = roles.template(roles.TEMPLATE[roles.WRONGNESS])
    p1 = fill(part1_t, values)
    assert f"The best proof of correct cells certifies C = 100 of T = {T:,}." in p1
    assert "Every wrong cell lies in this rest, because a certified cell is correct." in p1
    assert "if your checker returns W, then WrongCellsBound W graph w task, which says P(correct) ≤ 1 − W/T" in p1
    assert "  QuantileBounds task.bins w →\n  CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → WrongCellsBound n graph w task" in p1
    assert "a module of yours imports CompactCheck.SpecWrongReal" in p1 and "a stand-in for SpecWrongReal.lean" in p1
    assert f"K_w={T - K:,} (an estimate: T times the sampled probability of a wrong answer" in p1 and "numWrong" not in p1
    assert "covered_wrong(inputs): rows of cells (one bin index per position, 0 to 7)" in p1
    # the supervisor is told that an open cell can be neither correct nor wrong (the owner's, 11 December 2026)
    wrong = {**right, "record_id": "x/r002/a0/n/open000", "round": 2, "claim": "wrong", "certified": 7, "length": 900}
    rest = roles.remaining_space(cfg, entry, [right, wrong], None, None)
    assert f"R = T − C = {T - 100:,} cells are not certified correct; of them 7 are certified wrong" in rest
    assert ("Each open cell is correct and not yet certified, wrong and not yet proved wrong, or neither: on real inputs "
            "a cell can hold both right and wrong inputs, and then no count of cells settles it, on either side.") in rest
    assert "not limited to whole cells" in rest and "either correct and not yet certified, or wrong" not in rest
    # a proof described by real inputs (covered_points) is shown as such to the agents after it
    pts = {"status": "ok", "describes": True, "on": "points", "how": "drawn", "rows": 4000}
    assert roles.rest_access(pts, cfg).startswith("py/covered.py holds covered_points(x), which marks the real inputs")
    assert roles.open_access(pts, cfg).startswith("py/covered_wrong.py holds covered_wrong_points(x)")


def test_a_proof_of_wrong_inputs_is_scored_on_what_the_best_proof_left():
    ev = {"claim": "wrong", "T": 1000, "C": 900, "R": 100, "K_w": 40, "E": 50, "c": 10.0, "gamma": 1.0, "best_F": 1000.0}
    a = roles.wrong_arithmetic(ev, 30, 200)
    # F_w = L_w + gamma * c * (R - W) = 200 + 10 * 70; brute force on the rest costs c * R = 1000
    assert a["finishing_cost"] == 900 and a["score"] == pytest.approx(1000 / 900) and a["left_open"] == 70 and a["improves"] is True
    assert a["accuracy_between"] == [0.9, 0.97] and a["claim"] == "wrong"
    none = roles.wrong_arithmetic(ev, 0, 60)
    assert none["score"] == 1.0 and none["improves"] is False and "does not enter the score" in none["note"]
    half = roles.wrong_arithmetic({**ev, "gamma": 0.5}, 30, 200)
    assert half["finishing_cost"] == 200 + 0.5 * 10 * 70
    rng = {"T": 1000, "C": 900, "W": 30, "low": 0.9, "high": 0.97}
    assert roles.range_text(rng) == "at least 90.0000% (C / T = 900 / 1,000) and at most 97.0000% (1 − W / T, W = 30)"
    assert roles.range_text({**rng, "W": None, "high": None}).endswith("no upper bound is certified")


# a whole run -----------------------------------------------------------------------------------------------
def _service(monkeypatch):
    """The stand-in service of tests/test_open_lane_compiled.py, which also takes a proof of wrong inputs
    (`"claim": "wrong"`, the real service's policy v24) and then counts WRONG."""
    monkeypatch.setitem(compiled.COUNTS, NET, RIGHT)
    inner = compiled.run_service()
    seen = []

    def service(self, args, timeout_s):
        out = inner(self, args, timeout_s)
        if args[0] != "compile":
            m = json.loads((Path(args[1]) / "manifest.json").read_text())
            seen.append(m)
            if (m.get("scored") or {}).get("claim") == "wrong" and out.get("status") == "accepted":
                out.update(claim="wrong", certified_count=WRONG)
        return out

    monkeypatch.setattr(Session, "_service", service)
    return seen


def _covered_code(folder, entry, wrong: bool = False) -> str:
    """A covered function that marks the first RIGHT inputs the network answers correctly; wrong: a covered_wrong
    function that marks the first WRONG inputs it answers wrongly."""
    mask = correct_mask(folder, entry["id"])
    marked = (np.flatnonzero(~mask)[:WRONG] if wrong else np.flatnonzero(mask)[:RIGHT]).tolist()
    space = folder.input_space(entry["setting"])
    idx = " + ".join(f"inputs[:, {p}] * {int(np.prod(space[p + 1:]))}" for p in range(len(space)))
    return f"MARKED = {marked}\ndef {'covered_wrong' if wrong else 'covered'}(inputs):\n    return np.isin({idx}, MARKED)\n"


def _run(tmp_path, monkeypatch, scripts, config=None, **open_lane):
    path = compiled_run(tmp_path, monkeypatch, scripts, rounds_max=1, workflow_mode="free", neutral_names=True, **open_lane)
    raw = yaml.safe_load(path.read_text())
    raw.update(model="tests/rnn2nd_tiny", networks=[NET], baselines=False)  # this test model has no baseline recipes
    raw["open_lane"]["example"] = compiled.EXAMPLE
    path.write_text(yaml.safe_dump(raw))
    project = Path(raw["open_lane"]["lean_project"])
    (project / surfaces.WRONG_SPEC).parent.mkdir(parents=True, exist_ok=True)
    (project / surfaces.WRONG_SPEC).write_text(SPEC_WRONG)
    if config is not None:  # another backend than the fake one, on the same run
        raw.update(config)
        path.write_text(yaml.safe_dump(raw))
    seen = _service(monkeypatch)
    lines: list[str] = []
    ctx = loop.start(path, log=lines.append)
    return ctx, lines, seen


def _scripts() -> list[dict]:
    """What the seven sessions of the whole run do (the proof agent, the wrongness agent twice, the supervisor
    twice, the cost agent, the code reviewer), as the fake backend plays them; tests/test_openai_backend.py sends
    the same calls through a stand-in for OpenAI's API."""
    folder = load_model_folder(resolve("tests/rnn2nd_tiny"))
    entry = __import__("core.zoo", fromlist=["network_entry"]).network_entry(folder, NET)
    mine = COL.replace(NA, "N_model")  # what an agent of this run writes: the module its prompt names
    wrong = mine.replace("Candidate.Col", "Candidate.Wrong")
    lemma = "import Candidate.Col\n\nnamespace Candidate.Cost\n\ntheorem bill_le : True := trivial\n\nend Candidate.Cost\n"
    proof = {"calls": [
        call("run_python", network="model", code=_covered_code(folder, entry), save_as="py/covered.py"),
        call("lean_check", path="Candidate/Col.lean", source=mine, network="model", checker="Candidate.Col.D", certificate=[]),
        call("submit_candidate", network="model", modules=["Candidate/Col.lean"], scored=SCORED),
    ], "response": "CLAIM: a scored proof.\nWHY IT HELPS: it certifies 20.\nNOTES: the rest is open."}
    w1 = {"calls": [
        call("run_python", network="model", code="import covered\nprint(int(covered.covered(np.zeros((1, 3), dtype=int)).sum()))"),
        call("submit_candidate", network="model", modules=["Candidate/Col.lean"], scored={**SCORED, "claim": "right"}),
        call("run_python", network="model", code=_covered_code(folder, entry, wrong=True), save_as="py/covered_wrong.py"),
        call("lean_check", path="Candidate/Wrong.lean", source=wrong, network="model", checker="Candidate.Wrong.D", certificate=[]),
        call("submit_candidate", network="model", modules=["Candidate/Wrong.lean"],
             scored={"checker": "Candidate.Wrong.D", "sound": "Candidate.Wrong.D_sound", "certificate": []}),
    ], "response": "CLAIM: 30 inputs proved wrong.\nWHY IT HELPS: an upper bound.\nNOTES: 10 wrong inputs are left."}
    w2 = {"calls": [], "response": "CLAIM: nothing more.\nWHY IT HELPS: -\nNOTES: none."}
    sup = {"calls": [
        call("read_file", path="Run/round_001/answer.md"),
        call("read_file", path="Run/round_002/submissions/000/receipt.json"),
        call("read_file", path="Run/round_001/session.json"),
        call("submit_candidate", network="model", modules=["Candidate/Wrong.lean"],
             scored={"checker": "Candidate.Wrong.D", "sound": "Candidate.Wrong.D_sound", "certificate": [], "claim": "wrong"}),
    ], "response": "REVIEW: one proof, never tested on the rest.\nIDEA: the order of the tokens.\nRESULT: nothing new.\nOPEN: the ties."}
    sup2 = {"calls": [
        call("read_file", path="Run/round_004/answer.md"),  # its own first round is in the record now
        call("run_python", network="model", code=(
            "import covered, covered_wrong\nx = np.array([[a, b, c] for a in range(4) for b in range(4) for c in range(4)])\n"
            "print('open', int((~covered.covered(x) & ~covered_wrong.covered_wrong(x)).sum()))")),
    ], "response": "REVIEW: the open inputs are the ties.\nIDEA: the same.\nRESULT: 14 inputs stay open.\nOPEN: the ties."}
    cost = {"calls": [
        call("run_python", network="model", code="def cost(sizes, plan):\n    return 20000\n", save_as="py/cost_formula.py"),
        call("submit_candidate", network="model", modules=["Candidate/Col.lean"], scored=SCORED),
        call("lean_check", path="Candidate/Cost.lean", source=lemma, network="model"),
        call("submit_candidate", network="model", modules=["Candidate/Cost.lean"], kind="auxiliary", theorem="Candidate.Cost.bill_le"),
    ], "response": "STEPS: one loop over the inputs.\nTHEOREM: Candidate.Cost.bill_le.\nVERDICT: no gain.\nASSUMPTIONS: none."}
    review = {"calls": [call("read_file", path="Candidate/Col.lean")], "response": "VERDICT: clean\nFOUND: nothing stored.\nNOTES: none."}
    return [proof, w1, w2, sup, sup2, cost, review]


def test_a_free_run_with_every_agent_from_the_proof_round_to_the_report(tmp_path, monkeypatch):
    ctx, lines, seen = _run(tmp_path, monkeypatch, _scripts(),
                            wrongness=2, supervisor=2, cost=True, code_review=True, scaling=False)
    loop.drive(ctx)
    run = ctx.run
    assert run.done_rounds() == [0, 1, 2, 3, 4, 5, 6, 7], lines
    state = stages.read_state(run)
    assert {name: stages.rounds_of(st) for name, st in state["stages"].items()} == {
        "wrongness": [2, 3], "supervisor": [4, 5], "cost": [6], "code_review": [7]}
    records = run.read_archive()
    by_round = {k: [r for r in records if r["round"] == k] for k in range(1, 8)}
    T, K = 64, 24

    # round 1, the proof agent: a scored proof, with the function that says which inputs it certifies
    best = [r for r in by_round[1] if r["status"] == "ok"][0]
    assert best["certified"] == RIGHT and not best.get("stage") and "claim" not in best
    assert "py/covered.py: keep it in line with your best scored proof" in run.read(1, "prompt.md")

    # rounds 2 and 3, the wrongness agent: its own goal and score, on the rest of the best proof
    p2 = run.read(2, "prompt.md")
    assert p2.startswith(f"REMAINING SPACE\nThe best proof of correct inputs certifies C = {RIGHT} of T = {T}. This round works on "
                         f"the other R = {T - RIGHT}: prove as many of them wrong as you can.\npy/covered.py holds covered(inputs)")
    assert "The pipeline checked it (run on every input): it marks as many as the proof certifies" in p2
    assert "if your checker returns W, then W ≤ numWrong graph w task" in p2 and "a stand-in for SpecWrong.lean" in p2
    assert f"Evaluator values: T={T}, C={RIGHT}, R={T - RIGHT}, K_w={T - K} (reference count of wrong inputs)" in p2
    assert "ROUND 1 OF 2 for wrong inputs. Rounds of this kind after this one: 1." in p2 and "Network: model." in p2
    assert "brute force on the rest. No scored proof of wrong inputs yet: W = 0" in p2
    assert "py/covered.py: keep it in line" not in p2 and "Your answer of the latest round:\nCLAIM: a scored proof." in p2
    # its own file of the same kind: which inputs its proof proves wrong, saved with a scored proof of wrong inputs
    assert "- py/covered_wrong.py: keep it in line with your best scored proof of wrong inputs. It defines covered_wrong(inputs)" in p2
    p3 = run.read(3, "prompt.md")
    assert "ROUND 2 OF 2 for wrong inputs." in p3 and f"W = {WRONG:,} of R = {T - RIGHT}" in p3
    assert "Candidate/Wrong.lean (12 lines; round 2, submission 0, scored proof (30 wrong inputs, length" in p3
    assert "round 2 submission 0: accepted and scored: 30 wrong inputs" in p3 and "CLAIM: 30 inputs proved wrong." in p3
    log2 = tool_log(run, 2)
    assert log2[0]["tool"] == "run_python", log2[0]
    answers2 = run.read(2, "attempt_0/response_meta.json")["tool_calls"]
    assert answers2[0]["ok"] is True and answers2[0]["status"] == "ok", answers2[0]  # the checked covered.py is in its workspace
    assert answers2[1]["ok"] is False and "this session takes proofs of wrong inputs" in answers2[1]["error"]
    wrongs = [r for r in by_round[2] if r["status"] == "ok"]
    assert len(wrongs) == 1 and wrongs[0]["claim"] == "wrong" and wrongs[0]["stage"] == "wrongness" and wrongs[0]["certified"] == WRONG
    assert wrongs[0]["certified_accuracy_float"] is None and wrongs[0]["accuracy_at_most"] == 1 - WRONG / T
    assert [m["scored"].get("claim") for m in seen if m.get("scored")][:2] == [None, "wrong"]  # what the service was told
    sub = stages.submission_dir(run, wrongs[0])
    assert not (sub / covered.NAME).exists()  # a proof of wrong inputs certifies no input: no covered function with it
    assert (sub / covered.WRONG_NAME).is_file()  # its own function, as the session's workspace had it at that submission
    res = state["stages"]["wrongness"]["result"]
    assert (res["T"], res["C"], res["R"], res["K_w"], res["most_wrong"], res["scored"]) == (T, RIGHT, T - RIGHT, T - K, WRONG, 1)
    # the stand-in's bill is far above brute force on the rest of this tiny network: scored, and no better than it
    assert res["best"]["record_id"] == wrongs[0]["record_id"] and res["best"]["score"] == 1.0
    assert res["best"]["finishing_cost"] == wrongs[0]["length"] + (3588.75 / (T - RIGHT)) * (T - RIGHT - WRONG)

    # rounds 4 and 5, the supervisor: the run's record, no score formula, either kind of proof
    p4 = run.read(4, "prompt.md")
    assert p4.startswith("GOAL\nYou supervise a finished research run on this network.")
    # this run offers no library: no sentence on MechLib, and the second step ends as written
    assert "MechLib" not in p4 and "what would show you are wrong.\n3. Try it." in p4
    assert "ROUND 1 OF 2 of your work. Rounds of yours after this one: 1. Research/, py/, Candidate/ and your answer pass to your next round.\nRounds of the run:" in p4
    assert "Run/round_001/transcript.md" not in p4  # the fake backend writes no transcript
    for said in ("Run/round_001/prompt.md: the message it was sent", "Run/round_001/answer.md: its final answer",
                 "Run/round_001/submissions/000/ (accepted, 20 correct, length", "Run/round_002/submissions/000/ (accepted, 30 wrong, length",
                 "Run/round_002/workspace/: the Lean modules the session left: Candidate/Col.lean, Candidate/Wrong.lean",
                 "round 1 (the proof agent): 1 submission(s), 1 scored", "round 2 (wrong inputs): ", "round 3 (wrong inputs): no submission",
                 f"Best proof of correct inputs: round 1, submission 0: C = {RIGHT} of T = {T} inputs",
                 f"Best proof of wrong inputs: round 2, submission 0: W = {WRONG} wrong inputs",
                 f"R = T − C = {T - RIGHT} inputs are not certified correct; of them {WRONG} are certified wrong and {T - RIGHT - WRONG} are open",
                 f"Accuracy certified: at least {100 * RIGHT / T:.4f}% (C / T = {RIGHT} / {T}) and at most {100 * (1 - WRONG / T):.4f}%",
                 "Aim first at a better compact proof of correct inputs: one that certifies more of them, or the same more cheaply. "
                 "If you get one, the proof of wrong inputs still stands, since a certified input cannot be wrong, and the rest left "
                 "open is smaller: go on and prove more of that rest wrong. If you get none, use your idea on the wrong inputs "
                 "instead and improve the proof of wrong inputs. A count adds only inside one proof: to certify more inputs, extend "
                 "the best proof's checker so that one proof certifies them all; a second proof for the rest alone adds nothing to "
                 "it. The same holds for the wrong inputs.", "\"claim\": \"wrong\" in its scored block",
                 # the inputs no proof settles, as code, and what to do with them (the owner's, 8 December 2026)
                 "py/covered_wrong.py holds covered_wrong(inputs), which marks the inputs the best proof of wrong inputs proves "
                 "wrong, checked the same way: it marks as many as that proof certifies, and every marked input tested is one the "
                 "network answers wrongly. An input is open where both functions return False. Each open input is either correct "
                 "and not yet certified, or wrong and not yet proved wrong: settle as many as you can, from either side.",
                 "- py/covered.py: keep it in line with your best scored proof.",
                 "- py/covered_wrong.py: keep it in line with your best scored proof of wrong inputs."):
        assert said in p4, said
    assert "Score = " not in p4 and "max2_ladder" not in p4 and NET not in p4 and "rnn2nd" not in p4
    answers4 = run.read(4, "attempt_0/response_meta.json")["tool_calls"]
    assert [a["ok"] for a in answers4] == [True, True, False, True] and "no file Run/round_001/session.json" in answers4[2]["error"]
    # its second round goes on from its own first: that round's answer and workspace, and the record with round 4 in it
    p5 = run.read(5, "prompt.md")
    assert ("ROUND 2 OF 2 of your work. Rounds of yours after this one: 0. Go on from your own round before this one: do not "
            "repeat its review, and say under REVIEW only what you now see differently.\nYour answer of the latest round, "
            "research files, and carried Lean modules: ") in p5
    assert "REVIEW: one proof, never tested on the rest." in p5 and "Run/round_004/answer.md: its final answer" in p5
    assert "round 4 (supervisor): 1 submission(s), 1 scored" in p5
    answers5 = run.read(5, "attempt_0/response_meta.json")["tool_calls"]
    assert [a["ok"] for a in answers5] == [True, True]
    # both functions are in its workspace as the pipeline checked them: the open inputs are those neither marks
    assert "open 14" in tool_log(run, 5)[1]["outcome"]["output"]
    assert state["covered_wrong"]["verdict"] == {**state["covered_wrong"]["verdict"], "kind": "wrong", "describes": True,
                                                 "marked": WRONG, "certified": WRONG, "marked_right": 0}
    sup_res = state["stages"]["supervisor"]["result"]
    assert sup_res["review"] == "the open inputs are the ties." and sup_res["open"] == "the ties." and sup_res["rounds"] == [4, 5]
    assert [p["claim"] for p in sup_res["scored"]] == ["wrong"] and sup_res["better_than_the_run"] is False

    # the lock: after the supervisor, of the best proof of correct inputs; its covered function describes it
    assert state["lock"] == "taken" and state["locked"]["record_id"] == best["record_id"] and "by" not in state["locked"]
    assert state["covered"]["record_id"] == best["record_id"] and state["covered"]["verdict"]["describes"] is True
    order = [i for i, line in enumerate(lines) if "the supervisor (rounds 4 to 5)" in line or "after the proof rounds: locked" in line]
    assert len(order) == 2 and order[0] < order[1]

    # round 6, the cost round: the model and the tools, then the count and the theorem; lemmas only
    p6 = run.read(6, "prompt.md")
    assert p6.startswith("MODEL AND LABELED INPUTS\nNetwork: model.") and "THIS SESSION: THE COST AT EVERY SIZE" in p6
    assert "Save cost(sizes, plan) in py/cost_formula.py" in p6 and "It must return this proof’s bill, 20,000, at this network’s sizes." in p6
    assert "Brute force costs T × p + E" in p6 and "at this network's sizes: T = 64, p = " in p6 and "Score = " not in p6
    answers6 = run.read(6, "attempt_0/response_meta.json")["tool_calls"]
    assert answers6[1]["ok"] is False and "this session takes lemmas only" in answers6[1]["error"]
    c = state["stages"]["cost"]["result"]
    assert c["formula"] == {"status": "ok", "agrees": True, "value": 20000, "bill": 20000, "why": ""}
    assert len(c["lemmas"]) == 1 and c["verdict"] == "no gain." and c["steps"] == "one loop over the inputs."

    # round 7, the code review, in the proof agent's words for the model and with its own text
    p7 = run.read(7, "prompt.md")
    assert p7.startswith("MODEL AND LABELED INPUTS\nNetwork: model.") and "THIS SESSION: READ THE CHECKER" in p7
    assert "The best of its scored proofs" in p7 and "raising a score" not in p7
    assert state["stages"]["code_review"]["result"]["verdict"] == "clean"

    # every session was a free session with its own system message
    for k, who in ((2, roles.WRONGNESS), (4, roles.SUPERVISOR), (5, roles.SUPERVISOR), (6, roles.COST), (7, roles.CODE_REVIEW)):
        s = Session(run.round_path(k) / "attempt_0" / "open_lane")
        assert s.free() and backends.inventory(s)[1] == roles.SYSTEM_PROMPTS[who], who
        assert "research_write" in s.tool_names() and (s.path / "guide" / "checker.md").is_file()
    assert backends.inventory(Session(run.round_path(1) / "attempt_0" / "open_lane"))[1] == backends.FREE_SYSTEM_PROMPT

    # the run's own score rests on the proof agent's proof alone, and the report says what followed
    from core.open_lane.records import proof_records

    assert [r["record_id"] for r in proof_records(records) if r["status"] == "ok" and r["round"] >= 1] == [best["record_id"]]
    report = "\n".join(stages.report_lines(run))
    for said in ("### Proofs of wrong inputs", f"- Wrong inputs certified: {WRONG} (75.00% of the wrong ones).",
                 f"- Accuracy certified: between {100 * RIGHT / T:.4f}% and {100 * (1 - WRONG / T):.4f}% (C / T and 1 - W / T).",
                 "### The supervisor", "Its review:", "the open inputs are the ties.", "30 wrong inputs at length",
                 "in 2 rounds, worked on what the run left open", "`round_004/attempt_0/response.md` and `round_005/attempt_0/response.md`",
                 "wrong, by the function saved with it (never part of a score): the function of the wrong inputs describes the proof "
                 "(run on every input): it marks 30, the proof certifies 30 wrong, and none of the 30 marked ones tested is "
                 "answered correctly.",
                 "Which inputs it certifies, by the function saved with it (never part of a score): the covered function describes the proof",
                 "### The cost at every size", "- The count in Python (`py/cost_formula.py`): returns the proof's bill, 20,000, at this network's sizes.",
                 "Its verdict against brute force:", "### The reading of the checker"):
        assert said in report, said
    status = "\n".join(stages.status_lines(run))
    assert "proofs of wrong inputs (rounds 2 to 3): 1 scored" in status and "the supervisor (rounds 4 to 5): 1 scored proof(s) of its own" in status
    assert "the cost at every size (round 6): 1 lemma(s) accepted" in status


def test_the_supervisors_better_proof_is_the_one_locked(tmp_path, monkeypatch):
    """The lock is taken after the supervisor: a proof of correct inputs it submits, when it finishes cheaper than
    the run's own best, is the proof the later sessions are about, and the report says whose it is."""
    mine = COL.replace(NA, "N_model")
    better = mine.replace("Candidate.Col", "Candidate.Better")
    proof = {"calls": [
        call("lean_check", path="Candidate/Col.lean", source=mine, network="model", checker="Candidate.Col.D", certificate=[]),
        call("submit_candidate", network="model", modules=["Candidate/Col.lean"], scored={**SCORED, "certificate": [1, 2, 3, 4, 5, 6, 7]}),
    ], "response": "CLAIM: a scored proof.\nWHY IT HELPS: -\nNOTES: none."}
    sup = {"calls": [
        call("lean_check", path="Candidate/Better.lean", source=better, network="model", checker="Candidate.Better.D", certificate=[]),
        call("submit_candidate", network="model", modules=["Candidate/Better.lean"],
             scored={"checker": "Candidate.Better.D", "sound": "Candidate.Better.D_sound", "certificate": []}),
    ], "response": "REVIEW: a long certificate.\nIDEA: none is needed.\nRESULT: the same count, shorter.\nOPEN: nothing."}
    review = {"calls": [], "response": "VERDICT: clean\nFOUND: nothing.\nNOTES: none."}
    ctx, lines, seen = _run(tmp_path, monkeypatch, [proof, sup, review], supervisor=True, code_review=True, scaling=False)
    loop.drive(ctx)
    run = ctx.run
    assert run.done_rounds() == [0, 1, 2, 3], lines
    state = stages.read_state(run)
    records = run.read_archive()
    own = [r for r in records if r["round"] == 1 and r["status"] == "ok"][0]
    theirs = [r for r in records if r["round"] == 2 and r["status"] == "ok"][0]
    assert theirs["stage"] == "supervisor" and theirs["length"] < own["length"] and theirs["certified"] == own["certified"]
    assert state["locked"]["record_id"] == theirs["record_id"] and state["locked"]["by"] == "supervisor"
    assert state["stages"]["supervisor"]["result"]["better_than_the_run"] is True
    assert "Candidate.Better.D" in run.read(3, "prompt.md")  # the code review reads the proof that was locked
    assert "Aim first at a better compact proof of correct inputs" in run.read(2, "prompt.md")
    report = "\n".join(stages.report_lines(run))
    assert "(the supervisor's proof)" in report and "Its best proof of correct inputs finishes cheaper than the run's own best." in report
    assert "no usable covered function" in report  # neither proof came with one: said, and nothing depends on it
    # the run's own frontier is the proof agent's: the supervisor's proof is reported apart
    from core.open_lane.records import proof_records

    assert theirs["record_id"] not in {r["record_id"] for r in proof_records(records)}


def test_the_runs_record_is_read_only_and_holds_the_rounds_before_the_reader(tmp_path):
    run = tmp_path / "run"
    for k in (1, 2):
        a = run / f"round_{k:03d}" / "attempt_0"
        sub = a / "open_lane" / "submissions" / "000"
        (sub / "Candidate").mkdir(parents=True)
        (a / "open_lane" / "workspace" / "Candidate").mkdir(parents=True)
        (run / f"round_{k:03d}" / "prompt.md").write_text("the prompt\n")
        (a / "transcript.md").write_text("thinking\ncalling\n")
        (a / "response.md").write_text("CLAIM: x\n")
        (a / "open_lane" / "session.json").write_text("{}")
        (sub / "manifest.json").write_text("{}")
        (sub / "receipt.json").write_text(json.dumps({"status": "accepted", "certified_count": 5, "scoring": {"status": "scored", "length": 9}}))
        (sub / "Candidate" / "X.lean").write_text("-- x\n")
        (sub / "secret.txt").write_text("no")
        (a / "open_lane" / "workspace" / "Candidate" / "Draft.lean").write_text("-- draft\n")
    listing = record.files(run, 2)  # a reader in round 2 has round 1
    assert sorted(listing) == ["round_001/answer.md", "round_001/prompt.md", "round_001/submissions/000/Candidate/X.lean",
                               "round_001/submissions/000/manifest.json", "round_001/submissions/000/receipt.json",
                               "round_001/transcript.md", "round_001/workspace/Candidate/Draft.lean"]
    assert record.served(run, 2, "Run/round_001/answer.md") == run / "round_001" / "attempt_0" / "response.md"
    for path in ("Run/round_002/answer.md", "Run/round_001/session.json", "Run/round_001/submissions/000/secret.txt",
                 "Run/../x", "round_001/answer.md", "Run/round_001/attempt_0/response.md"):
        assert record.served(run, 2, path) is None, path
    text = record.map_text(run, 3)
    assert "round 1:\n  Run/round_001/prompt.md: the message it was sent, 1 lines" in text and "round 2:" in text
    assert "Run/round_001/submissions/000/ (accepted, 5 correct, length 9): Candidate/X.lean, manifest.json, receipt.json" in text
    assert text.endswith("Research/, py/ and the accepted Lean modules (Candidate/) are in your own workspace, as the run left them.")
    assert record.map_text(run, 1) == "The run has no finished round."
