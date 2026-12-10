"""models/rnn-2nd-argmax3-real: ARC's 32-weight networks for the second-largest of 3 numbers, on real inputs
(encoding "real", core/inputs.py): the networks of models/rnn-2nd-argmax3 (the grid), the architecture, task and
cells of models/rnn-2nd-argmax10-real. A proof counts cells, one bin per position of 1,024 bins of equal
probability of the standard normal: 2^30 cells."""

import importlib.util
from pathlib import Path

import numpy as np
import pytest

from core import inputs
from core.model_folder import load_model_folder
from core.train import training_key
from core.util import sha256_file
from core.zoo import load_weights, networks

REPO = Path(__file__).resolve().parent.parent
MODEL = REPO / "models" / "rnn-2nd-argmax3-real"
TEN = REPO / "models" / "rnn-2nd-argmax10-real"
GRID = REPO / "models" / "rnn-2nd-argmax3"
N, RUN, LEAF = 1024 ** 3, "rnn-2nd-argmax3-real-k1024-s0", 154
PROBE_BILL = 32 * 1022 * 6  # the dry start's probe: I.rmuladd (6 operations) for 32 inner bins, each with every inner bin


def _script(name):
    spec = importlib.util.spec_from_file_location(f"{name}_real3", TEN / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_the_code_is_the_ten_number_folders():
    """One architecture and one task at two sizes: model.py and task.py are copies."""
    for name in ("model.py", "task.py"):
        assert (MODEL / name).read_bytes() == (TEN / name).read_bytes()


def test_the_zoo_is_arcs_weights_with_the_table_of_cut_points():
    f = load_model_folder(MODEL)
    lo, hi = inputs.normal_cut_table(1024)
    nets = networks(f, split=None)
    assert sorted(n["seed"] for n in nets) == [0, 1, 2, 3, 4]
    assert {n["seed"] for n in nets if n["split"] == "held_out"} == {1}
    for n in nets:
        w = load_weights(f, n["id"], allow_held_out=True)
        src = f.path / n["source"]["file"]
        assert sha256_file(src) == n["source"]["sha256"]
        with np.load(src, allow_pickle=False) as z:
            assert np.array_equal(w["input"], z["input"].reshape(-1)) and w["input"].shape == (4,)
            assert np.array_equal(w["recurrent"], z["recurrent"]) and np.array_equal(w["readout"], z["readout"])
        assert set(w) == {"input", "recurrent", "readout", "bin_lo", "bin_hi"}
        assert all(v.dtype == np.float32 for v in w.values())
        assert np.array_equal(w["bin_lo"], lo) and np.array_equal(w["bin_hi"], hi) and lo.shape == (1023,)
        assert n["training_key"] == training_key(f, n["setting"], n["seed"])
        assert n["n_inputs"] == N and n["correct"] is None


def test_the_networks_are_the_grid_runs_networks():
    """The five networks of models/rnn-2nd-argmax3, which reads them on the grid of the bins' medians, so a run
    here and a run there are about one network; and ARC's files are the same bytes."""
    real, grid = load_model_folder(MODEL), load_model_folder(GRID)
    for seed in range(5):
        a = load_weights(real, f"rnn-2nd-argmax3-real-k1024-s{seed}", allow_held_out=True)
        b = load_weights(grid, f"rnn-2nd-argmax3-k1024-s{seed}", allow_held_out=True)
        assert all(np.array_equal(a[k], b[k]) for k in ("input", "recurrent", "readout"))
        assert np.array_equal(inputs.bin_medians(1024), b["values"][:, 0])
        name = f"2nd_argmax_4_3_s{seed}.npz"
        assert (MODEL / "algzoo" / name).read_bytes() == (GRID / "algzoo" / name).read_bytes()


def test_p_right_is_estimated_from_drawn_real_inputs_and_close_to_the_grids_count():
    f, grid = load_model_folder(MODEL), load_model_folder(GRID)
    on_grid = {n["seed"]: n["real_correct"] / n["n_inputs"] for n in networks(grid, split=None)}  # counted exactly
    nets = networks(f, split=None)
    for n in nets:
        s = n["real_sample"]
        assert s["inputs"] == 1 << 24 and s["distribution"] == "normal"
        assert n["real_accuracy"] == s["right"] / s["inputs"] and n["real_correct"] == N * s["right"] // s["inputs"]
        assert 0 < s["standard_error"] < 2e-4
        assert abs(n["real_accuracy"] - on_grid[n["seed"]]) < 5e-4  # the grid misses a little near ties
    best = max(nets, key=lambda n: n["real_correct"])
    assert best["id"] == RUN and 0.9843 < best["real_accuracy"] < 0.9847  # 98.455% by the solid angles (24 November)


def test_e_and_b_are_what_the_lean_service_charges():
    """E: every number of the weights, the table of cut points included. B: E and, per cell, the supplied rule
    for one cell: twice the single leaf's price of each operation (3 products of a number with the 4 input
    weights, 3 ReLUs of 4, 2 matrix products of 4 by 4 and one of 3 by 4, 2 sums of 4) and the comparison with the
    2 other logits. 154 is also what the Lean service bills a cell on this network (its tests, and the dry start
    of rnn-2nd-argmax3-real-dry: 1,020 cells run, bill 157,080)."""
    assert LEAF == 2 * (3 * 4 + 3 * 4 + 2 * 4 * 4 + 3 * 4 + 2 * 4) + 2 and 1020 * LEAF == 157_080
    f = load_model_folder(MODEL)
    for n in networks(f, split=None):
        assert n["E"] == 4 + 16 + 12 + 2 * 1023 and n["B"] == n["E"] + N * LEAF and n["cost_model"] == "cost-v4"
    assert networks(f, split=None)[0]["B"] == 165_356_242_974


def test_what_the_rule_for_one_cell_reaches_is_what_the_configs_say():
    """config/pilot/rnn-2nd-argmax3-real-ptl-1.yaml and rnn-2nd-argmax10-real-ptl-1.yaml say how far the rule for
    one cell reaches, from models/rnn-2nd-argmax10-real/cell_reach.py (floats). Here on fewer cells: about 69% of
    all cells of the 3-number network, none of the 10-number network's; every cell the rule accepts is right at
    every point tried; and the corner test (linear on the box and right at its corners) reaches further."""
    reach = _script("cell_reach")
    m = reach.measure(load_model_folder(MODEL), RUN, cells=20_000, seed=1, points=16, corners=-1)
    assert 0.68 < m["rule"] / m["cells"] < 0.705 and 0.99 < m["runs"] / m["cells"] < 0.993
    assert m["rule_not_points"] == 0 and m["linear_not_points"] == 0
    assert 0.95 < m["linear"] / m["cells"] < 0.965 and 0.968 < m["points"] / m["cells"] < 0.98
    ten = reach.measure(load_model_folder(TEN), "rnn-2nd-argmax10-real-k1024-s5", cells=20_000, seed=1, points=0, corners=0)
    assert ten["rule"] == 0 and ten["widths"][-1] > 50 * ten["widths"][2] > 0


def _scored(e, certified, length, k=1, i=0):
    return {"run_id": "r", "round": k, "attempt": 0, "record_id": f"r{k}/{i}", "network": e["id"], "lane": "open", "submission": i,
            "claimed_count": certified, "setting": e["setting"], "status": "ok", "certified": certified, "n_inputs": e["n_inputs"],
            "length": length, "length_by_rule": {"bill": length - e["E"], "extract": e["E"], "read": 0}, "knob": 1.0}


def test_the_runs_first_prompts_build(tmp_path, monkeypatch):
    """The run's own config (rnn-2nd-argmax3-real-ptl-2), as the loop starts it, up to the prompts of round 1 (no
    proof yet) and round 2 (one scored proof), as tests/test_rnn_2nd_argmax10_real.py does at 10 numbers. From
    the Lean project's sources; no service call and no model. The scoreboard speaks of cells and of the
    cell-by-cell price (no rule for a cell is supplied), and its numbers are those of 2^30 cells."""
    from tests.test_surface import PROJECT

    if PROJECT is None or not (PROJECT / "CompactCheck" / "SpecReal.lean").is_file():
        pytest.skip("needs the Lean project's sources with networks on real inputs (policy v20)")
    from core.archive import RunDir
    from core.loop import select_networks
    from core.open_lane import surface, workflow
    from core.open_lane.prompt import build_open_lane_prompt
    from core.open_lane.session import Session
    from core.run_config import merge, read_run_config_file

    raw = read_run_config_file(REPO / "config" / "pilot" / "rnn-2nd-argmax3-real-ptl-2.yaml")
    raw.update(backend="fake", runs_dir=str(tmp_path / "runs"), sandbox="auto")
    raw["open_lane"] = {**raw["open_lane"], "lean_project": str(PROJECT), "work_dir": str(tmp_path / "work"), "fake_scripts": []}
    cfg = merge(raw)
    ol = cfg["open_lane"]
    assert ol["inputs"] == "real" and cfg["metric"] == "cost_of_finishing" and ol["knowledge"] == "minimal"
    assert surface.surface_name(ol) == "minimal-real" and workflow.templates(cfg) == workflow.TEMPLATES_REAL
    assert ol["start_drafts"] == [] and cfg["rounds_max"] == 5 and ol["discovery_rounds"] == 1
    folder = load_model_folder(REPO / cfg["model"])
    entries = select_networks(folder, cfg)
    assert [(e["id"], e["n_inputs"]) for e in entries] == [(RUN, N)]
    e = entries[0]
    run = RunDir(tmp_path / "runs", cfg["run_id"])
    run.create(cfg)
    workflow.record(run.path, cfg)
    run.round_path(0).mkdir(parents=True)
    run.mark_done(0)  # no baseline record: nothing is run on 2^30 cells
    monkeypatch.setattr(Session, "_service", lambda self, args, timeout_s: {"ok": True, "messages": ""})
    first = build_open_lane_prompt(cfg, folder, entries, run, 1)
    flat = " ".join(first.part1.split())
    assert "98.451%" in flat and f"{N:,} cells" in flat and "def CellsBound" in first.part1
    # the prompt gives the inputs and how the output is read, and points to the label function: never the task in words
    assert "Which output is correct is defined by the label function" in flat
    assert "second-largest" not in flat.lower() and "correct output is the" not in flat.lower()
    assert "Score: 1.000 (cost of finishing; the cell-by-cell price is 1.000)" in first.part2
    assert f"B = {e['B']:,}" in first.part2 and "brute force" not in first.part2
    # no rule for a cell, in the prompt or in what it pastes; arithmetic on ranges, as every run has
    whole = first.part1 + first.part2
    assert "rule for one cell" not in whole and "rcell" not in whole and "CellRule" not in whole
    assert "From CompactCheck/RangeOps.lean:" in first.part1 and "From CompactCheck/Ranges.lean:" in first.part1
    assert "a test of one cell that accepts none" in flat and "theorem cellOk_right" in first.part1
    assert "CompactCheck/BinTables.lean, CompactCheck/CutPoints.lean" in flat
    for text in (first.part1, first.part2):  # the prompt never says where the network comes from, or what works
        low = text.lower()
        assert "algzoo" not in low and "alignment research" not in low and "corner" not in low
    run.round_path(1).mkdir(parents=True, exist_ok=True)
    run.append_archive([_scored(e, N // 8, 5_000_000)])
    run.mark_done(1)
    second = build_open_lane_prompt(cfg, folder, entries, run, 2)
    left = e["real_correct"] - N // 8
    ratio = e["B"] / (5_000_000 + left * LEAF)
    assert 1.16 < ratio < 1.17
    assert f"Score: {ratio:.3f} (cost of finishing; the cell-by-cell price is 1.000)" in second.part2
    assert f"certifying {N // 8:,} of the {e['real_correct']:,} right cells (estimated)" in second.part2
    assert f"plus {left:,} cells at the cell-by-cell price at {LEAF}.0 each" in second.part2
    assert "covering cells still uncertified" in second.part2 and "inputs still uncertified" not in second.part2
    assert "k1024: n_ctx=3, n_bins=1024, d_hidden=4 (1,073,741,824 cells)" in first.part1


def test_the_whole_loop_runs_on_the_runs_config_with_a_scripted_agent_and_the_real_service(tmp_path):
    """The run's own config from start to report, with a scripted stand-in for the agent and the real Lean service
    (no API call): a discovery round with a Python experiment on the weights, a formalization round that compiles
    and submits the dry start's probe (accepted and scored: arithmetic on ranges with the table, 196,224
    operations, and no cell counted, since no rule for a cell is supplied), idle rounds, the lock, the
    reading of the locked checker, the status and the report. A run on real inputs had not gone through the loop
    before this; the first start of a run on 2^100 inputs stopped in a part no test had reached."""
    import json

    import yaml

    from tests.test_surface import BUILT, LEAN, PROJECT

    if LEAN is None or PROJECT is None or not {"CompactCheck.SpecReal", "CompactCheck.CellRule", "CompactCheck.SemanticsKernel"} <= set(BUILT) \
            or not (PROJECT / ".lake" / "build" / "bin" / "acceptcheck").is_file():
        pytest.skip("needs the Lean project built with networks on real inputs (policy v20) and its acceptcheck")
    from core import loop, report
    from core.open_lane import stages
    from core.run_config import read_run_config_file

    probe = (REPO / "config" / "pilot" / "start" / "rnn-2nd-argmax3-real-probe" / "Probe.lean").read_text()
    cand = {"id": "c001", "title": "Ranges of the bins' numbers", "mechanism_claim": "none yet: the table's ranges, combined",
            "proof_sketch": "arithmetic on ranges with the table", "predictions": ["no cell counted"],
            "experiment_refs": ["Research/results/shape.json"], "counterexamples": [], "estimated_coverage": 0,
            "estimated_cost": PROBE_BILL, "cost_estimation_method": "6 a pair of inner bins", "unresolved_questions": [], "agent_assessment": "a probe"}
    code = ("import json\nimport numpy as np\n"
            "x = np.random.default_rng(0).standard_normal((1000, 3))\n"
            "a, R, U = weights['input'], weights['recurrent'], weights['readout']\n"
            "h = np.maximum(np.outer(x[:, 0], a), 0)\n"
            "for t in (1, 2):\n    h = np.maximum(x[:, t:t + 1] * a + h @ R.T, 0)\n"
            "right = float(((h @ U.T).argmax(1) == np.argsort(-x, axis=1)[:, 1]).mean())\n"
            "json.dump({'right_of_1000': right, 'keys': sorted(weights)}, open('out/Research/results/shape.json', 'w'))\nprint(right)\n")

    def call(tool, **args):
        return {"tool": tool, "args": args}

    idle = {"calls": [], "response": "CLAIM: nothing new.\nWHY IT HELPS: -\nNOTES: none."}
    scripts = [
        {"calls": [call("research_write", path="Research/candidates/c001.json", text=json.dumps(cand)),
                   call("run_python", code=code, network=RUN, outputs=["Research/results/shape.json"]),
                   call("research_write", path="Research/shortlist.json", text=json.dumps([{"id": "c001", "reason": "the only one"}]))],
         "response": "CLAIM: c001.\nWHY IT HELPS: -\nNOTES: none."},
        {"calls": [call("lean_check", path="Candidate/Probe.lean", source=probe, network=RUN, candidate_id="c001"),
                   call("submit_candidate", network=RUN, modules=["Candidate/Probe.lean"], candidate_id="c001",
                        scored={"checker": "Candidate.Probe.D", "sound": "Candidate.Probe.D_sound", "certificate": []})],
         "response": "CLAIM: no cell yet.\nWHY IT HELPS: -\nNOTES: none."},
        idle, idle, idle,
        {"calls": [call("read_file", path="Candidate/Probe.lean")],
         "response": "I read the checker.\n\nVERDICT: clean\nFOUND: nothing.\nNOTES: its only literals are positions in the table."},
    ]
    paths = []
    for i, sc in enumerate(scripts):
        p = tmp_path / f"s{i}.json"
        p.write_text(json.dumps(sc))
        paths.append(str(p))
    raw = read_run_config_file(REPO / "config" / "pilot" / "rnn-2nd-argmax3-real-ptl-2.yaml")
    raw.update(backend="fake", runs_dir=str(tmp_path / "runs"), sandbox="auto", model=str(MODEL))
    raw["open_lane"] = {**raw["open_lane"], "lean_project": str(PROJECT), "work_dir": str(tmp_path / "work"), "fake_scripts": paths}
    path = tmp_path / "run.yaml"
    path.write_text(yaml.safe_dump(raw))
    lines: list[str] = []
    ctx = loop.start(path, log=lines.append)
    loop.drive(ctx)
    run = ctx.run
    assert run.done_rounds() == [0, 1, 2, 3, 4, 5, 6]
    shape = json.loads((run.path / "research" / "results" / "shape.json").read_text())
    assert shape["keys"] == ["bin_hi", "bin_lo", "input", "readout", "recurrent"] and 0.97 < shape["right_of_1000"] <= 1
    ok = [r for r in run.read_archive() if r["status"] == "ok"]
    assert len(ok) == 1 and ok[0]["certified"] == 0 and ok[0]["n_inputs"] == N
    assert ok[0]["length"] == PROBE_BILL + 2078 and ok[0]["phase"] == "formalization" and ok[0]["research_candidate"] == "c001"
    third = run.read(3, "prompt.md")
    assert "rule for one cell" not in third and "rcell" not in third
    # the scoreboard counts a proof once it certifies a cell; the receipt and the lock state this one as it is
    assert "No proof yet: finishing is the cell-by-cell price, B = 165,356,242,974." in third
    assert f"ok, certified 0, length {PROBE_BILL + 2078:,} (bill {PROBE_BILL:,})" in third
    assert f"scored proof (0 cells, length {PROBE_BILL + 2078:,})" in third
    state = stages.read_state(run)
    # a proof that certifies nothing still stands above 1.000: finishing pays for the right cells, B for every cell
    assert state["locked"]["certified"] == 0 and round(state["locked"]["ratio"], 3) == 1.016
    assert state["stages"]["code_review"]["result"]["verdict"] == "clean"
    text = report.build_report(run.path).read_text()
    assert f"0 of 1,057,111,616 right cells (estimated) certified at length {PROBE_BILL + 2078:,} (B 165,356,242,974; cost of finishing 1.016)" in text
    assert any("locked" in line and "0 certified" in line for line in lines)
    # the accuracy of a network on real inputs is measured on drawn inputs: where the status states it, it says so
    assert "of 0.98451 (sampled: 16,777,216 drawn inputs, standard error 0.003%)" in loop.status_text(run)


def test_an_accuracy_measured_on_drawn_inputs_is_stated_as_sampled():
    """A network on real inputs has infinitely many inputs: its accuracy is an estimate from drawn inputs, and the
    report, the final table and the scoreboard say so beside the figure. A network on tokens is counted on all its
    inputs and gets no note."""
    import json

    from core.scoring import sampled_note

    assert sampled_note(None) == "" and sampled_note({}) == ""
    e = [x for x in json.loads((MODEL / "zoo" / "manifest.json").read_text())["networks"] if x["id"] == RUN][0]
    assert sampled_note(e["real_sample"]) == " (sampled: 16,777,216 drawn inputs, standard error 0.003%)"


WRONG_PROBE = """import Protected.N_model
import CompactCheck.SpecWrongReal
import CompactCheck.CountedOps

namespace Candidate.WrongProbe

open CompactCheck Protected.N_model

def D : Checker := fun I => pure I.nzero

theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → WrongCellsBound n graph w task := by
  intro w c n cost hq h
  have h' : (pure Interp.counting.nzero : CostM Nat).run ⟨w, c⟩ [] = some (n, cost) := h
  simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h'
  have h0 : n = 0 := h'.1.symm
  exact wrongCellsBound_of_le hq (by omega)

end Candidate.WrongProbe
"""


def test_the_free_run_takes_a_proof_of_wrong_cells_from_the_real_service(tmp_path):
    """The free run's own config through its wrongness round, with a scripted stand-in for the agents and the real
    Lean service (no API call; the Lean service's policy v25): the wrongness agent submits a proof of wrong cells on
    a checker that counts none, and the service asks its theorem for WrongCellsBound under the table, accepts it,
    and says so in the receipt. The prompt, the tools and the run's log say cells."""
    import json

    import yaml

    from tests.test_surface import BUILT, LEAN, PROJECT

    if LEAN is None or PROJECT is None or not {"CompactCheck.SpecReal", "CompactCheck.SpecWrongReal"} <= set(BUILT) \
            or not (PROJECT / ".lake" / "build" / "bin" / "acceptcheck").is_file():
        pytest.skip("needs the Lean project built with proofs of wrong cells (policy v25) and its acceptcheck")
    from core import loop
    from core.open_lane import stages
    from core.run_config import read_run_config_file

    def call(tool, **args):
        return {"tool": tool, "args": args}

    scripts = [
        {"calls": [], "response": "CLAIM: nothing yet.\nWHY IT HELPS: -\nNOTES: none."},
        {"calls": [call("lean_check", path="Candidate/WrongProbe.lean", source=WRONG_PROBE, network="model",
                        checker="Candidate.WrongProbe.D", certificate=[]),
                   call("submit_candidate", network="model", modules=["Candidate/WrongProbe.lean"],
                        scored={"checker": "Candidate.WrongProbe.D", "sound": "Candidate.WrongProbe.D_sound", "certificate": []})],
         "response": "CLAIM: no cell proved wrong yet.\nWHY IT HELPS: the statement.\nNOTES: none."},
        {"calls": [call("read_file", path="Run/round_002/answer.md")],
         "response": "REVIEW: nothing proved.\nIDEA: none.\nRESULT: nothing new.\nOPEN: everything."},
    ]
    paths = []
    for i, sc in enumerate(scripts):
        p = tmp_path / f"s{i}.json"
        p.write_text(json.dumps(sc))
        paths.append(str(p))
    raw = read_run_config_file(REPO / "config" / "pilot" / "rnn-2nd-argmax3-real-free-1.yaml")
    raw.update(backend="fake", runs_dir=str(tmp_path / "runs"), sandbox="auto", model=str(MODEL), rounds_max=1)
    raw["open_lane"] = {**raw["open_lane"], "lean_project": str(PROJECT), "work_dir": str(tmp_path / "work"), "fake_scripts": paths,
                        "wrongness": 1, "supervisor": 1, "cost": False, "code_review": False}
    path = tmp_path / "run.yaml"
    path.write_text(yaml.safe_dump(raw))
    lines: list[str] = []
    ctx = loop.start(path, log=lines.append)
    loop.drive(ctx)
    run = ctx.run
    assert run.done_rounds() == [0, 1, 2, 3], lines
    p2 = run.read(2, "prompt.md")
    assert "then WrongCellsBound W graph w task, which says P(correct) ≤ 1 − W/T" in p2 and "numWrong" not in p2
    assert "a module of yours imports CompactCheck.SpecWrongReal" in p2 and "ROUND 1 OF 1 for wrong cells." in p2
    wrong = [r for r in run.read_archive() if r["round"] == 2 and r.get("status") not in (None, "no_submission")]
    assert len(wrong) == 1 and wrong[0]["stage"] == "wrongness" and wrong[0]["claim"] == "wrong", wrong
    assert wrong[0]["status"] == "ok" and wrong[0]["certified"] == 0
    receipt = json.loads((stages.submission_dir(run, wrong[0]) / "receipt.json").read_text())
    assert receipt["claim"] == "wrong" and receipt["policy_version"] == "open-lane-policy-v25"
    tools = json.loads((run.round_path(2) / "attempt_0" / "open_lane" / "session.json").read_text())["role"]
    assert tools == {"name": "wrongness", "claim": "wrong", "cells": True}
    assert any(line.strip().startswith("proofs of wrong cells (round 2): none scored (1 submission(s))") for line in lines), lines
    # the supervisor may submit either claim, and is told the one on cells
    p3 = run.read(3, "prompt.md")
    assert "A proof of wrong cells is submitted with \"claim\": \"wrong\" in its scored block, and its module imports " \
        "CompactCheck.SpecWrongReal." in p3


def test_the_continuation_of_the_free_run_loads_and_names_a_run_it_can_continue(tmp_path):
    """config/pilot/rnn-2nd-argmax3-real-free-1-continue.yaml goes on with the free run of 10 December: the same
    model, networks and libraries, no start drafts, and an earlier run with one complete proof round (round 1, with
    round 2 stopped before its end) is one it can continue."""
    import yaml

    from core.open_lane import continuation
    from core.run_config import load_run_config

    earlier = "rnn-2nd-argmax3-real-free-fable52-g1-r3"
    overrides = {"agent_model": "claude-fable-5-2", "effort": "xhigh", "rounds_max": 2, "auth": "api_key",
                 "sandbox": "seatbelt", "runs_dir": str(tmp_path)}
    cfg = load_run_config(REPO / "config/pilot/rnn-2nd-argmax3-real-free-1-continue.yaml",
                          run_id=earlier + "-2", overrides=overrides)
    base = load_run_config(REPO / "config/pilot/rnn-2nd-argmax3-real-free-1.yaml", run_id=earlier,
                           overrides={**overrides, "rounds_max": 3})
    ol = cfg["open_lane"]
    assert ol["continue_from"] == earlier and ol["start_drafts"] == [] and ol["workflow_mode"] == "free"
    assert (cfg["model"], cfg["networks"]) == (base["model"], base["networks"])
    assert ol["libraries"] == base["open_lane"]["libraries"] == ["mathlib", "mechlib-plus"]
    assert (ol["wrongness"], ol["supervisor"], ol["cost"], ol["code_review"]) == (2, 2, True, True)
    assert cfg["api_budget"] == {"run_usd": 200, "round_usd": 40} and cfg["rounds_max"] == 2
    # an earlier run as the Mac has it: round 1 done, round 2 stopped
    run = tmp_path / earlier
    for k in (0, 1, 2):
        (run / f"round_00{k}").mkdir(parents=True)
    (run / "round_000" / "DONE").write_text("")
    (run / "round_001" / "DONE").write_text("")
    (run / "config.yaml").write_text(yaml.safe_dump(base))
    assert continuation.proof_rounds(run) == ([1], [2])
    assert continuation.check_parent(cfg, tmp_path / cfg["run_id"]) == []
