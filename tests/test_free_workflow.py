"""The free workflow (core/open_lane/workflow.py, mode free; docs/decisions/free-workflow.md): one kind of proof
round, in which the agent chooses the order of Python and Lean itself, with the seven tools, the owner's system
message and the prompt core/agent/prompts/open_lane_free_v1.md.

What is tested here: the setting and what it needs, the tools of a free round, labels as data (the prompt's
examples and run_python's label_inputs, never the code that makes them), the rules file a session gives the
agent to read, the sums a receipt and a preview come with, the prompt of each round of a whole run on stand-ins
for Lean and its service, and that nothing a free run shows the agent is forbidden by its surface."""

from __future__ import annotations

import json
import os
from pathlib import Path

import numpy as np
import pytest

from core import loop
from core.agent.build_prompt import load_template, placeholders
from core.model_folder import load_model_folder
from core.open_lane import backends, free_prompt, workflow
from core.open_lane.session import FREE_TOOLS, RESEARCH_TOOLS_COMPILED, Session, ToolError
from core.run_config import RunConfigError, load_run_config, merge, resolve
from core.util import REPO_ROOT
from tests.test_open_lane_compiled import COL, SCORED, compiled_run, project_with_the_example, tool_log
from tests.test_stages import A, call

OWNER = ("You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks compute. "
         "In this run, use what you learn about the model’s internal computation to build a compact proof of a lower "
         "bound on its accuracy. Use Python to develop and test hypotheses, and Lean to build checkers and prove them "
         "sound. You are free to choose the order. Submit a working checker when you expect it to improve the score. "
         "Only a scored receipt can establish a new best result.")
FREE_RUNS = ("rnn-2nd-argmax3-real-free-1", "rnn-2nd-argmax10-real-free-1", "attn-max4-free-1", "linear-max4-free-1")


@pytest.fixture(autouse=True)
def _stand_ins(request):
    if request.node.get_closest_marker("real_surface") is None:
        from tests.conftest import STAND_IN_SURFACE

        d = request.getfixturevalue("stand_in_surface")
        (d / "minimal-real").mkdir()  # a run on real inputs has a surface of its own: a stand-in for it too
        (d / "minimal-real" / "SURFACE.yaml").write_text(STAND_IN_SURFACE.replace(
            "  - lean-toolchain\n", "  - examples/open_lane/rnn_real_tiny_start/\n  - lean-toolchain\n"))


NETS = {"tests/max2_ladder": A, "tests/rnn2nd_real_tiny": "rnn2nd_real_tiny-k8-s0"}
REAL_EXAMPLE = "examples/open_lane/rnn_real_tiny_start/Candidate/RnnRealTinyStart.lean"


def _cfg(tmp_path: Path, model: str = "tests/max2_ladder", **open_lane) -> dict:
    project = project_with_the_example(tmp_path)
    if model == "tests/rnn2nd_real_tiny":  # the worked example of a run on real inputs, and its specification
        open_lane = {"example": REAL_EXAMPLE, **open_lane}
        for rel in (REAL_EXAMPLE, "CompactCheck/CorrectReal.lean", "CompactCheck/SpecReal.lean"):
            (project / rel).parent.mkdir(parents=True, exist_ok=True)
            (project / rel).write_text("-- a stand-in")
    return {"extends": str(REPO_ROOT / "config" / "pilot" / "base.yaml"), "run_id": "x", "model": model, "backend": "fake",
            "rounds_max": 3, "runs_dir": str(tmp_path / "runs"), "networks": [NETS[model]],
            "open_lane": {"lean_project": str(project), "work_dir": str(tmp_path / "work"), "workflow_mode": "free", "neutral_names": True,
                          "instance": "compiled", **open_lane}}


def _load(tmp_path: Path, cfg: dict) -> dict:
    import yaml

    p = tmp_path / "cfg.yaml"
    p.write_text(yaml.safe_dump(cfg))
    return load_run_config(p)


def _session(tmp_path: Path, model: str = "tests/max2_ladder", k: int = 1, **open_lane) -> tuple[Session, dict, list[dict]]:
    cfg = _load(tmp_path, _cfg(tmp_path, model, **open_lane))
    folder = load_model_folder(resolve(cfg["model"]))
    entries = loop.select_networks(folder, cfg)
    run = tmp_path / "run"
    workflow.record(run, cfg)
    s = Session.create(run / f"round_{k:03d}" / "attempt_0" / "open_lane", cfg, cfg["model"], entries, run)
    return s, cfg, entries


# the setting ---------------------------------------------------------------------------------------------
def test_the_free_mode_is_a_third_workflow_with_one_kind_of_round(tmp_path):
    cfg = _load(tmp_path, _cfg(tmp_path))
    assert workflow.mode(cfg) == "free" and workflow.is_free(cfg) and workflow.is_scheduled(cfg) and not workflow.is_phased(cfg)
    assert [workflow.phase(cfg, k) for k in (0, 1, 2, 3, 4)] == [None, "free", "free", "free", None]
    assert workflow.template(cfg, 2) == "open_lane_free_v1" == workflow.TEMPLATE_FREE
    sched = workflow.schedule(cfg)
    assert sched["mode"] == "free" and sched["rounds_max"] == 3 and "discovery_rounds" not in sched
    with pytest.raises(RunConfigError, match="free is for runs whose checker the service runs"):
        _load(tmp_path, {**_cfg(tmp_path), "open_lane": {**_cfg(tmp_path)["open_lane"], "instance": "kernel"}})
    with pytest.raises(RunConfigError, match="workflow_mode must be one of interleaved, python_then_lean, free"):
        _load(tmp_path, _cfg(tmp_path, workflow_mode="freely"))


def test_the_runs_prepared_for_the_free_workflow_are_their_bases_but_for_the_mode():
    for name in FREE_RUNS:
        cfg = load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml")
        raw = (REPO_ROOT / "config" / "pilot" / f"{name}.yaml").read_text()
        base = load_run_config(REPO_ROOT / "config" / "pilot" / raw.split("extends: ", 1)[1].split()[0])
        assert workflow.mode(cfg) == "free" and workflow.mode(base) == "python_then_lean"
        differ = {k for k in set(cfg["open_lane"]) | set(base["open_lane"]) if cfg["open_lane"].get(k) != base["open_lane"].get(k)}
        # and the agent's names for the network, and the agents after the proof agent (tests/test_roles.py)
        assert differ - {"wrongness"} == {"workflow_mode", "neutral_names", "supervisor", "cost"}, (name, differ)
        assert {k for k in cfg if k != "open_lane" and cfg[k] != base[k]} == {"run_id"}
        assert cfg["rounds_max"] == base["rounds_max"] and cfg["open_lane"]["libraries"] == ["mathlib", "mechlib-plus"]
        assert len(cfg["networks"]) == 1 and cfg["metric"] == "cost_of_finishing"


# the tools and the system message ------------------------------------------------------------------------
def test_a_free_round_has_the_seven_tools_worded_without_phases_and_the_owners_system_message(tmp_path):
    from core.agent.backends.claude_code import isolation_problems
    from core.open_lane.mcp_server import tool_list

    s, cfg, entries = _session(tmp_path)
    assert s.phase() == "free" and s.free() and s.tools is FREE_TOOLS
    names = [t["name"] for t in tool_list(s)]
    assert names == ["lean_check", "run_python", "search_library", "read_file", "submit_candidate", "research_write", "research_list"]
    told = json.dumps(tool_list(s))
    assert "discovery" not in told and "formalization" not in told and "shortlist" not in told
    assert set(FREE_TOOLS["run_python"]["schema"]["properties"]) == {"code", "network", "save_as", "files", "outputs", "label_inputs"}
    assert "label_inputs" not in RESEARCH_TOOLS_COMPILED["run_python"]["schema"]["properties"]  # another workflow's is as it was
    assert "claimed_count" not in FREE_TOOLS["lean_check"]["schema"]["properties"]  # the service runs the checker
    tools, system = backends.inventory(s)
    assert tools == tuple(f"mcp__cpl__{n}" for n in names)
    assert system == backends.FREE_SYSTEM_PROMPT == OWNER
    init = {"type": "system", "subtype": "init", "session_id": "s", "tools": list(tools), "skills": [], "slash_commands": [],
            "mcp_servers": [{"name": "cpl", "status": "connected"}], "model": "m"}
    assert isolation_problems(init, tools, {"cpl"}, required="cpl") == []
    assert backends._init_problem(json.dumps(init), tools) is None


# labels as data ------------------------------------------------------------------------------------------
def test_run_python_labels_the_inputs_it_is_given_and_the_code_never_sees_what_makes_them(tmp_path):
    s, cfg, entries = _session(tmp_path)
    folder = load_model_folder(resolve(cfg["model"]))
    rows = [[3, 7], [7, 3], [5, 5], [0, 23]]
    want = np.asarray(folder.task.label(np.array(rows), folder.sizes(entries[0]["setting"]))).tolist()
    out = s.call("run_python", {"network": A, "label_inputs": rows, "code": (
        "import os\nprint(label_inputs.tolist(), labels.tolist())\n"
        "print(sorted(f for f in os.listdir('.') if f.endswith('.py')), sorted(os.listdir('labelled')))\n"
        "np.save('py/more.npy', np.array([[1, 2], [2, 1], [9, 9]]))")})
    assert out["python"] == {"ok": True, "raised": None}, out
    first, second = out["output"].splitlines()
    assert first == f"{rows} {want}"
    assert "task.py" not in second and "model.py" in second and "['inputs.npy', 'labels.npy']" in second
    assert out["labelled"] == {"rows": 4, "in_scope": ["label_inputs", "labels"]}
    # more rows than a call holds: a .npy of the Python workspace, by its path
    out = s.call("run_python", {"network": A, "label_inputs": "py/more.npy", "code": "print(labels.tolist(), label_inputs.shape)"})
    assert out["output"].strip() == f"{np.asarray(folder.task.label(np.array([[1, 2], [2, 1], [9, 9]]), {})).tolist()} (3, 2)"
    # without label_inputs there are no labels
    out = s.call("run_python", {"network": A, "code": "print('labels' in dir())"})
    assert out["output"].strip() == "False"
    log = [json.loads(line) for line in (s.path / "tools.jsonl").read_text().splitlines()]
    assert log[0]["args"]["label_inputs"] == "4 rows" and log[0]["outcome"]["labelled"] == 4  # the log keeps no rows
    for bad, why in (([[1, 2, 3]], "rows of 2 numbers"), ([[1, 24]], "outside the input space"), ([[0.5, 1]], "whole numbers"),
                     ("py/none.npy", "py/<name>.npy"), ("../x.npy", "py/<name>.npy"), ({"all": True}, "list of rows"),
                     ([["a", 1]], "rows of numbers")):
        with pytest.raises(ToolError, match=why):
            s.call("run_python", {"network": A, "label_inputs": bad, "code": "print(1)"})


def test_label_inputs_is_a_free_rounds_argument_only(tmp_path):
    s, _, _ = _session(tmp_path, k=2, workflow_mode="python_then_lean", discovery_rounds=1)
    assert s.phase() == "formalization" and not s.free()
    with pytest.raises(ToolError, match="does not take"):
        s.call("run_python", {"network": A, "label_inputs": [[1, 2]], "code": "print(1)"})


@pytest.mark.parametrize("model", ["tests/max2_ladder", "tests/rnn2nd_real_tiny"])
def test_the_prompts_first_tool_call_runs_as_it_is_printed(tmp_path, model):
    """The example call of the prompt, in the sandbox: the weights go into the model, and its answers are printed
    beside the labels of the very rows the prompt shows."""
    s, cfg, entries = _session(tmp_path, model)
    folder = load_model_folder(resolve(cfg["model"]))
    x, y = free_prompt.example_rows(cfg, folder, entries[0])
    text = free_prompt.quickstart(folder, entries[0], x)
    shown = free_prompt.labeled_examples(x, y)
    assert text.startswith(f'run_python(network="{entries[0]["id"]}", label_inputs=[[') and len(shown.split("; ")) == free_prompt.EXAMPLES
    out = s.call("run_python", {"network": entries[0]["id"], "label_inputs": x[:free_prompt.QUICKSTART_ROWS].tolist(),
                                "code": free_prompt.quickstart_code(text)})
    assert out["python"] == {"ok": True, "raised": None}, out
    lines = out["output"].splitlines()
    assert len(lines) == free_prompt.QUICKSTART_ROWS + 1 and lines[-1].startswith("agreement ")
    for line, lab in zip(lines[:-1], y.tolist()):
        assert " prediction " in line and line.endswith(f" label {lab}")
    if folder.task.ENCODING == "real":  # real numbers to two decimals, no two equal in a row
        assert all(len(set(r)) == len(r) and all(round(v, 2) == v for v in r) for r in x.tolist())


# the rules file ------------------------------------------------------------------------------------------
def test_a_free_session_holds_the_checkers_rules_as_a_file_the_agent_reads(tmp_path):
    s, cfg, entries = _session(tmp_path)
    out = s.call("read_file", {"path": "guide/checker.md", "lines": 400})
    text = "\n".join(line.split(": ", 1)[1] if ": " in line else "" for line in out["text"].splitlines())
    for part in ("# The checker's rules", "## 2. The statement, which must match exactly",
                 "CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task",
                 "CostM.exec (D p Interp.counting)", "## 4. What a checker may use", "## 5. Limits", "## 7. Submission format",
                 'submit_candidate(network="model", modules=["Candidate/MyChecker.lean"]', "## 8. Worked example"):
        assert part in text, part
    assert "{" not in text.replace('scored={"checker"', "").replace("⟨", "") or placeholders(text) == set()
    assert s.state["guide"] == ["guide/checker.md"] and (s.path / "guide" / "checker.md").is_file()
    with pytest.raises(ToolError):
        s.call("read_file", {"path": "guide/other.md"})
    with pytest.raises(ToolError):
        s.call("read_file", {"path": "guide/../session.json"})
    # another workflow's session has no such file
    (tmp_path / "o").mkdir()
    other, _, _ = _session(tmp_path / "o", k=2, workflow_mode="python_then_lean", discovery_rounds=1)
    assert "guide" not in other.state
    with pytest.raises(ToolError):
        other.call("read_file", {"path": "guide/checker.md"})


def test_on_real_inputs_the_rules_and_the_prompt_speak_of_cells_and_of_the_table(tmp_path):
    cfg = _load(tmp_path, _cfg(tmp_path, "tests/rnn2nd_real_tiny"))
    folder = load_model_folder(resolve(cfg["model"]))
    entries = loop.select_networks(folder, cfg)
    if not workflow.is_real(cfg):
        pytest.skip("the stand-in model is not configured for real inputs")
    guide = free_prompt.guide_text(cfg, folder, entries)
    assert "QuantileBounds task.bins w →" in guide and "CellsBound n graph w task" in guide and "cellsBound_of_le" in guide
    st = free_prompt.static_values(cfg, folder, entries)
    assert st["UNIT"] == "cell" and "CellsBound C graph w task" in st["WHAT_TO_PROVE"] and "an estimate" in st["REFERENCE_KIND"]
    assert "real numbers per input" in st["INPUT_SPACE"] and "cells" in st["INPUT_SPACE"]


# the sums --------------------------------------------------------------------------------------------------
def test_the_arithmetic_is_the_scores_own():
    from core.scoring import cost_of_finishing

    ev = {"T": 576, "K": 570, "E": 448, "B": 170368, "c": 170368 / 576, "best_F": 170368}
    a = free_prompt.arithmetic(ev, 500, 20448)
    F = 20448 + (170368 / 576) * 70
    assert a["finishing_cost"] == F and a["fraction"] == 500 / 576 and a["left_uncertified"] == 70 and a["improves"]
    assert a["score"] == pytest.approx(cost_of_finishing([{"length": 20448, "certified": 500, "n_inputs": 576}], 570, 170368))
    none = free_prompt.arithmetic(ev, 0, 448)  # certifies nothing: never in the score, whatever its sum
    assert none["score"] == 1.0 and not none["improves"] and "certifies nothing" in none["note"]
    assert none["finishing_cost"] == pytest.approx(448 + 170368 / 576 * 570)
    worse = free_prompt.arithmetic(ev, 1, 400_000)
    assert worse["score"] == 1.0 and not worse["improves"] and "note" not in worse
    assert free_prompt.arithmetic(ev, 576, 448)["left_uncertified"] == 0  # a count above K leaves nothing, and never less


# a whole run -----------------------------------------------------------------------------------------------
def test_a_free_run_on_stand_ins_round_by_round(tmp_path, monkeypatch):
    """Three rounds with patience 1. Round 1 is Python alone and submits nothing; round 2 previews and submits a
    scored proof; round 3 does nothing. Every round runs, with the same template and system message, and each
    prompt's second part is rebuilt from what the rounds before it left."""
    r1 = {"calls": [
        call("run_python", network=A, label_inputs=[[3, 7], [7, 3]], code="print(labels.tolist())"),
        call("research_write", path="Research/notes.md", text="the larger token decides"),
        call("read_file", path="guide/checker.md"),
    ], "response": "Thinking aloud first.\nCLAIM: a hypothesis, untested in Lean.\nWHY IT HELPS: fewer inputs to check.\nNOTES: try columns next."}
    r2 = {"calls": [
        call("lean_check", path="Candidate/Col.lean", source=COL, network=A, checker="Candidate.Col.D", certificate=[]),
        call("submit_candidate", network=A, modules=["Candidate/Col.lean"], scored=SCORED),
    ], "response": "CLAIM: scored.\nWHY IT HELPS: columns.\nNOTES: none."}
    r3 = {"calls": [], "response": "CLAIM: nothing more.\nWHY IT HELPS: -\nNOTES: none."}
    path = compiled_run(tmp_path, monkeypatch, [r1, r2, r3], rounds_max=3, workflow_mode="free", neutral_names=True)
    lines: list[str] = []
    ctx = loop.start(path, log=lines.append)
    loop.drive(ctx)
    run = ctx.run
    assert run.done_rounds()[:4] == [0, 1, 2, 3] and not any("patience" in line for line in lines), lines
    assert any("workflow free: 3 rounds" in line for line in lines) and any("round 1: free" in line for line in lines)
    assert workflow.recorded(run.path)["schedule"]["mode"] == "free"
    entry = ctx.entries[0]
    p1, p2, p3 = (run.read(k, "prompt.md") for k in (1, 2, 3))
    part1_t, part2_t = load_template("open_lane_free_v1")
    for k, p in ((1, p1), (2, p2), (3, p3)):
        meta = run.read(k, "meta.json")["prompt"]
        assert meta["template"] == "open_lane_free_v1" and meta["phase"] == "free" and meta["workflow_mode"] == "free"
        assert placeholders(p) <= {"MyChecker"} or not placeholders(p)  # every slot is filled
        assert p.startswith("GOAL\nFind a mechanistic property of this network\u2019s computation")
        assert "Network: model. Sizes: " in p and "Examples (input, correct label): [" in p
        assert A not in p and "max2_ladder" not in p and "`import Protected.N_model`" in p  # the agent's names, not the repo's
        assert "L = E + checker bill + number of certificate entries\nF = L + γ × c × max(0, K − C)\nScore = B / best F" in p
        assert ", γ=1.\n" in p  # the score as it always was, unless the run sets finishing_gamma
        assert f"T={entry['n_inputs']:,}, K={entry['real_correct']:,} (exact: the network run on every input), E={entry['E']:,}" in p
        assert "CLAIM: What you established and its status." in p and "guide/checker.md" in p
        assert f"ROUND {k} OF 3. Scheduled rounds after this one: {3 - k}." in p
        assert "discovery" not in p.lower() and "formalization" not in p.lower() and "shortlist" not in p.lower()
        folder = load_model_folder(resolve(ctx.cfg["model"]))
        assert str(getattr(folder.task, "GROUP_LABEL", "\0")).lower() not in p.lower()  # never what the label is, in words
    assert p1.split("ROUND 1 OF 3")[0] == p2.split("ROUND 2 OF 3")[0] == p3.split("ROUND 3 OF 3")[0]  # part 1, every round
    # round 1: brute force, nothing behind it
    assert f"the brute-force baseline. No scored proof yet: C = 0, F = B = {entry['B']:,}, score 1.000." in p1
    assert "Recent submission outcomes, including reasons for refusals: none yet" in p1
    assert "none yet: this is the run's first round" in p1
    # round 2: what round 1 left, from its CLAIM on (and not what it said before that)
    assert "CLAIM: a hypothesis, untested in Lean.\nWHY IT HELPS: fewer inputs to check.\nNOTES: try columns next." in p2
    assert "Thinking aloud first." not in p2 and "Research/notes.md" in p2 and "No scored proof yet" in p2
    # round 3: the receipt, and the scored proof as the one to beat
    rec = [r for r in run.read_archive() if r["round"] == 2 and r["status"] == "ok"][0]
    assert f"a scored proof (round 2, submission {rec['submission']})" in p3
    assert f"C = {rec['certified']:,} of T = {entry['n_inputs']:,} inputs" in p3 and f"L = {rec['length']:,}" in p3
    assert f"Beat F = {rec['length']:,}." in p3 and f"round 2 submission {rec['submission']}: " in p3 and "Candidate/Col.lean" in p3
    assert "CLAIM: scored." in p3 and "a hypothesis, untested" not in p3  # the latest round's answer, not an older one
    # the tools as round 1 and 2 used them
    log1, log2 = tool_log(run, 1), tool_log(run, 2)
    assert [e["tool"] for e in log1] == ["run_python", "research_write", "read_file"] and log1[0]["outcome"]["labelled"] == 2
    session2 = Session(run.round_path(2) / "attempt_0" / "open_lane")
    ev = session2.state["evaluator"]
    assert {k: ev[k] for k in ("T", "K", "E", "B")} == {"T": entry["n_inputs"], "K": entry["real_correct"], "E": entry["E"], "B": entry["B"]}
    assert ev["best_F"] == rec["length"] + ev["c"] * max(0, entry["real_correct"] - rec["certified"])  # after its submission
    answers = run.read(2, "attempt_0/response_meta.json")["tool_calls"]
    assert all(a.get("ok", True) for a in answers), answers
    assert not any(r["status"] == "no_submission" and "phase" in (r.get("error") or "") for r in run.read_archive())
    # status and the report name the workflow and what its rounds used
    said = workflow.lines(run)
    assert said[0] == "Workflow (free):" and "rounds 1 to 3 configured, 3 done (1, 2, 3)" in said[1]
    assert "run_python 1" in said[1] and "submit_candidate 1" in said[1] and "lean_check 1" in said[1]


def test_a_preview_and_a_receipt_come_with_their_sums_and_only_the_receipt_moves_the_best(tmp_path, monkeypatch):
    from core.open_lane import inspect
    from tests.test_open_lane_compiled import inspect_run, run_service

    monkeypatch.setattr(Session, "_service", run_service())
    monkeypatch.setattr(inspect, "inspect_submission", inspect_run)
    s, cfg, entries = _session(tmp_path)
    e = entries[0]
    s.set_evaluator({"T": e["n_inputs"], "K": e["real_correct"], "E": e["E"], "B": e["B"], "c": e["B"] / e["n_inputs"],
                     "best_F": e["B"], "network": e["id"]})
    out = s.call("lean_check", {"path": "Candidate/Col.lean", "source": COL, "network": e["id"], "checker": "Candidate.Col.D", "certificate": []})
    sums = out["scoring_preview"]["arithmetic"]
    assert sums["status"] == "provisional: a preview, not a receipt" and sums["length"] == out["scoring_preview"]["run"]["length"]
    assert sums["improves"] and Session(s.path).state["evaluator"]["best_F"] == e["B"]  # a preview moves nothing
    out = s.call("submit_candidate", {"network": e["id"], "modules": ["Candidate/Col.lean"], "scored": SCORED})
    assert out["status"] == "accepted" and out["arithmetic"]["finishing_cost"] == sums["finishing_cost"] and "status" not in out["arithmetic"]
    assert Session(s.path).state["evaluator"]["best_F"] == sums["finishing_cost"]
    again = s.call("submit_candidate", {"network": e["id"], "modules": ["Candidate/Col.lean"], "scored": SCORED})
    assert again["arithmetic"]["improves"] is False  # the same proof does not beat itself


# what a free run shows -------------------------------------------------------------------------------------
def test_every_slot_of_the_template_is_filled_and_the_owners_wording_is_kept():
    part1, part2 = load_template("open_lane_free_v1")
    assert placeholders(part2) == {"ROUND", "TOTAL_ROUNDS", "ROUNDS_AFTER_THIS", "INCUMBENT", "RECENT_RECEIPTS", "HANDOFF", "BUDGETS"}
    assert placeholders(part1) == {"UNIT", "UNITS", "NETWORK_ID", "SIZES", "PROTECTED_MODULE", "INPUT_SPACE", "OUTPUT_SPACE",
                                   "LABELED_EXAMPLES", "MODEL_SOURCE", "MODEL_QUICKSTART", "WHAT_TO_PROVE", "T", "K",
                                   "REFERENCE_KIND", "E", "B", "C_UNIT", "C_SOURCE", "GAMMA", "METRIC_DEFINITIONS", "LIBRARY_TOOLS",
                                   "LIBRARY_USE", "WORKSPACE_MAP", "CHECKER_REFERENCES"}
    # how to use the libraries (the owner's words, 8 December 2026; the third sentence his of 11 December): in the
    # closing paragraph, and only in a run that offers libraries
    assert "advances the proof.{LIBRARY_USE} Save useful code and evidence as you go:" in part1
    assert free_prompt.library_use([]) == "" and free_prompt.library_use([{"name": "mathlib", "title": "Mathlib"}]) == (
        " The libraries hold general mathematics, proved once. Use them freely for the steps of your argument. They know "
        "nothing about this network: the ideas must come from its weights, and the libraries may prove them cheaply. "
        "Study how this network computes, form ideas of your own from its weights, and use the libraries to prove them.")
    assert "do not build your proof from them alone" not in free_prompt.LIBRARY_USE
    # the supervisor's sentence on MechLib as a source of ideas (11 December): only in a run that offers MechLib, in
    # either view
    mech = " Inspiration may also come from MechLib: MechLib/INDEX.md lists what it proves."
    assert free_prompt.library_ideas([]) == "" and free_prompt.library_ideas([{"name": "mathlib", "title": "Mathlib"}]) == ""
    for name in ("mechlib", "mechlib-plus"):
        assert free_prompt.library_ideas([{"name": "mathlib", "title": "Mathlib"}, {"name": name, "title": "MechLib"}]) == mech
    assert "{LIBRARY_IDEAS}" not in part1
    for kept in ("Aim to beat the best cost of finishing shown for this round.",
                 "Lean checks soundness and computes the count and bill. Python reports the fraction, full length, finishing "
                 "cost, and score. Use receipts for scored results; label estimates and previews as provisional.",
                 "Use Python or Lean in whatever order advances the proof.",
                 "WHY IT HELPS: The mechanism and its effect on coverage and cost. Give C/T, L, and F for a scored proof.",
                 "NOTES: Useful files, failed approaches, and the next question worth testing."):
        assert kept in part1, kept
    assert free_prompt.WHAT_TO_PROVE[False] == (
        "An input is correct when the logit of its target label strictly exceeds every competing logit. Prove that for any "
        "weights, certificate, and optional plan, if your checker returns C, then C ≤ numCorrect graph w task. On the supplied "
        "weights this certifies accuracy of at least C/T.")


LEAN = Path(os.environ.get("COMPACT_PROOF_LEAN", "~/Desktop/VerifiedMechanisms/LeanFormalisations/CompactCheck")).expanduser()
HAVE_LEAN = (LEAN / "scripts" / "accept.py").is_file() and (LEAN / "MechLib" / "INDEX.md").is_file()


@pytest.mark.real_surface
@pytest.mark.skipif(not HAVE_LEAN, reason="the Lean project with MechLib is not at COMPACT_PROOF_LEAN")
@pytest.mark.parametrize("name", FREE_RUNS)
def test_nothing_a_prepared_free_run_shows_the_agent_is_forbidden_by_its_surface(name):
    """The check a run makes before it starts (loop.check_surface), on the real Lean project: the prompt's first
    part, the rules file, the tools' own descriptions and run_python's folder, against the surface's forbidden
    words and the model folder's; and the prompt is a fraction of the phased workflow's."""
    cfg = load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml", overrides={"open_lane.lean_project": str(LEAN)})
    folder = load_model_folder(resolve(cfg["model"]))
    entries = loop.select_networks(folder, cfg)
    assert loop.check_surface(cfg, folder, entries, lambda *a: None)
    shown = free_prompt.shown_texts(cfg, folder, entries)
    assert set(shown) == {"the free prompt's first part", "the free prompt's second part (its template)",
                          "the file guide/checker.md of a free run's sessions", "the free run's tools, as their definitions describe them"}
    part1 = shown["the free prompt's first part"]
    assert len(part1) < 30_000 and not placeholders(part1.split("```python")[0])
    label = getattr(folder.task, "GROUP_LABEL", None)
    for text in shown.values():
        assert not label or label.lower() not in text.lower()
        assert folder.task.DESCRIPTION not in text
    assert f"Lean import: `import Protected.N_" in part1 and "MechLib/INDEX.md" in part1
