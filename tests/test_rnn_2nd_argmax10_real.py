"""models/rnn-2nd-argmax10-real: ARC's 432-weight networks for the second-largest of 10 numbers, on real inputs
(encoding "real", core/inputs.py). A proof counts cells, one bin per position of 1,024 bins of equal probability of
the standard normal, and the zoo carries a table of bounds of the bins' cut points; P(right) is estimated from
drawn real inputs."""

import importlib.util
from fractions import Fraction
from pathlib import Path
from statistics import NormalDist

import numpy as np
import pytest
import torch

from core import inputs
from core.model_folder import load_model_folder
from core.train import training_key
from core.util import sha256_file
from core.zoo import load_module, load_weights, networks

REPO = Path(__file__).resolve().parent.parent
MODEL = REPO / "models" / "rnn-2nd-argmax10-real"
GRID = REPO / "models" / "rnn-2nd-argmax10"
N, RUN = 1024 ** 10, "rnn-2nd-argmax10-real-k1024-s5"


def _make_zoo():
    spec = importlib.util.spec_from_file_location("make_zoo_real", MODEL / "make_zoo.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_the_zoo_is_arcs_weights_with_the_table_of_cut_points():
    f = load_model_folder(MODEL)
    lo, hi = inputs.normal_cut_table(1024)
    for n in networks(f, split=None):
        w = load_weights(f, n["id"], allow_held_out=True)
        src = f.path / n["source"]["file"]
        assert sha256_file(src) == n["source"]["sha256"]
        with np.load(src, allow_pickle=False) as z:
            assert np.array_equal(w["input"], z["input"].reshape(-1)) and w["input"].shape == (16,)
            assert np.array_equal(w["recurrent"], z["recurrent"]) and np.array_equal(w["readout"], z["readout"])
        assert set(w) == {"input", "recurrent", "readout", "bin_lo", "bin_hi"}
        assert all(v.dtype == np.float32 for v in w.values())
        assert np.array_equal(w["bin_lo"], lo) and np.array_equal(w["bin_hi"], hi) and lo.shape == (1023,)
        assert n["training_key"] == training_key(f, n["setting"], n["seed"])
        assert n["n_inputs"] == N and n["correct"] is None


def test_the_networks_are_the_grid_folders_networks():
    """The same six networks as models/rnn-2nd-argmax10, which reads them on the grid of the bins' medians."""
    real, grid = load_model_folder(MODEL), load_model_folder(GRID)
    for seed in range(6):
        a = load_weights(real, f"rnn-2nd-argmax10-real-k1024-s{seed}", allow_held_out=True)
        b = load_weights(grid, f"rnn-2nd-argmax10-k1024-s{seed}", allow_held_out=True)
        assert all(np.array_equal(a[k], b[k]) for k in ("input", "recurrent", "readout"))
        assert np.array_equal(inputs.bin_medians(1024), b["values"][:, 0])


def test_the_table_bounds_the_cut_points():
    """Each bound lies on its side of the quantile: checked against an independent computation at 40 digits when
    mpmath is there, else against the float64 quantile. (The Lean service tests the table exactly.)"""
    lo, hi = inputs.normal_cut_table(1024)
    assert np.all(lo <= hi) and np.all(lo[1:] > hi[:-1]) and lo[511] == hi[511] == 0
    assert float(np.max(hi.astype(np.float64) - lo.astype(np.float64))) < 5e-7
    try:
        import mpmath as mp
    except ImportError:
        nd = NormalDist()
        for j in range(1, 1024):
            q = nd.inv_cdf(j / 1024)
            assert float(lo[j - 1]) <= q <= float(hi[j - 1])
        return
    mp.mp.dps = 40
    for j in range(1, 1024):
        p = mp.mpf(j) / 1024
        a, b = Fraction(float(lo[j - 1])), Fraction(float(hi[j - 1]))
        assert mp.ncdf(mp.mpf(a.numerator) / a.denominator) <= p <= mp.ncdf(mp.mpf(b.numerator) / b.denominator)


def test_p_right_is_estimated_from_drawn_real_inputs():
    f = load_model_folder(MODEL)
    nets = networks(f, split=None)
    assert sorted(n["seed"] for n in nets) == [0, 1, 2, 3, 4, 5]
    assert {n["seed"] for n in nets if n["split"] == "held_out"} == {1}
    for n in nets:
        s = n["real_sample"]
        assert s["inputs"] == 1 << 24 and s["distribution"] == "normal"
        assert n["real_accuracy"] == s["right"] / s["inputs"] and n["real_correct"] == N * s["right"] // s["inputs"]
        assert 0 < s["standard_error"] < 1e-4
    best = max(nets, key=lambda n: n["real_correct"])
    assert best["id"] == RUN and 0.952 < best["real_accuracy"] < 0.954  # ARC: 95.3% on standard normal inputs


def test_drawing_inputs_is_repeatable_and_agrees_with_an_independent_recurrence():
    mz = _make_zoo()
    f = load_model_folder(MODEL)
    w = load_weights(f, RUN)
    module = mz.module_of(f, "k1024", w)
    right = mz.sampled_right(f, "k1024", module, samples=50_000, seed=3)
    assert mz.sampled_right(f, "k1024", module, samples=50_000, seed=3) == right  # a fixed seed
    x = inputs.normal_inputs(10, 50_000, np.random.default_rng(3))
    a, R, U = (w[k].astype(np.float64) for k in ("input", "recurrent", "readout"))
    h = np.maximum(np.outer(x[:, 0], a), 0.0)
    for t in range(1, 10):
        h = np.maximum(x[:, t:t + 1] * a + h @ R.T, 0.0)
    lg = h @ U.T
    lab = np.argsort(-x, axis=1)[:, 1]  # ARC's label: x.argsort(-1)[..., -2]
    assert np.array_equal(lab, np.argsort(x, axis=1)[:, -2])
    own = lg[np.arange(len(x)), lab]
    lg[np.arange(len(x)), lab] = -np.inf
    assert int((own > lg.max(axis=1)).sum()) == right


def test_the_module_reads_numbers_and_a_cell_as_its_bins_medians():
    f = load_model_folder(MODEL)
    m = load_module(f, RUN)
    x = inputs.normal_inputs(10, 100, np.random.default_rng(1))
    with torch.no_grad():
        out = m(inputs.real_tensor(x).float())
    assert out.shape == (100, 10)
    cells = np.random.default_rng(2).integers(0, 1024, size=(50, 10))
    enc = f.encode(cells, "k1024")
    assert enc.shape == (50, 10, 1)
    assert np.allclose(enc[:, :, 0].numpy(), inputs.bin_medians(1024)[cells].astype(np.float32))


@pytest.mark.parametrize("ranges, want", [
    ([(5, 5), (9, 9), (1, 1)], 0),          # one cell: bins 9 > 5 > 1
    ([(5, 5), (5, 5), (1, 1)], None),       # the two largest in one bin
    ([(5, 5), (9, 9), (5, 5)], None),       # the second and third largest in one bin
    ([(9, 9), (5, 5), (1, 1), (1, 1)], 1),  # a tie below the label is fine
    ([(4, 6), (8, 9), (0, 3)], 0),          # a box whose order is fixed
    ([(4, 6), (6, 9), (0, 3)], None),       # bin 6 is in both of the top two ranges
])
def test_a_cell_has_one_label_when_the_two_largest_bins_are_apart(ranges, want):
    f = load_model_folder(MODEL)
    sizes = {"n_ctx": len(ranges), "n_bins": 16, "d_hidden": 16}
    assert f.task.constant_label(ranges, sizes) == want
    if want is not None:  # every real input of the box has that label
        q = [NormalDist().inv_cdf(j / 16) for j in range(1, 16)]
        edges = [-6.0] + q + [6.0]
        rng = np.random.default_rng(0)
        for _ in range(200):
            x = np.array([[rng.uniform(edges[r[0]], edges[r[1] + 1]) for r in ranges]])
            assert f.task.label(x, sizes)[0] == want


def test_e_and_b_are_what_the_lean_service_charges():
    """E: every number of the weights, the table of cut points included (the service counts every weight of the
    network file). B: E and, per cell, the Lean service's rule for one cell, an interval leaf of cost-v3: twice the
    single leaf's price of each operation (10 products of a number with the 16 input weights, 10 ReLUs of 16, 9
    matrix products of 16 by 16 and one of 10 by 16, 9 sums of 16) and the comparison with the 9 other logits."""
    f = load_model_folder(MODEL)
    leaf = 2 * (10 * 16 + 10 * 16 + 9 * 16 * 16 + 10 * 16 + 9 * 16) + 9
    assert leaf == 5865
    for n in networks(f, split=None):
        assert n["E"] == 16 + 256 + 160 + 2 * 1023 and n["B"] == n["E"] + N * leaf and n["cost_model"] == "cost-v4"
    small = load_model_folder(REPO / "tests" / "rnn2nd_real3")
    for n in networks(small, split=None):  # 154 a cell: the bill the service's test measured in Lean (1 December)
        assert n["E"] == 4 + 16 + 12 + 2 * 1023 and n["B"] == n["E"] + 1024 ** 3 * 154


def _scored(e, certified, length, k=1, i=0):
    return {"run_id": "r", "round": k, "attempt": 0, "record_id": f"r{k}/{i}", "network": e["id"], "lane": "open", "submission": i,
            "claimed_count": certified, "setting": e["setting"], "status": "ok", "certified": certified, "n_inputs": e["n_inputs"],
            "length": length, "length_by_rule": {"bill": length - e["E"], "extract": e["E"], "read": 0}, "knob": 1.0}


def test_the_real_runs_first_prompts_build(tmp_path, monkeypatch):
    """The real run's own config, as the loop starts it, up to the prompts of round 1 (no proof yet) and round 2
    (one scored proof), as tests/test_rnn_2nd_argmax10.py does for the grid run (whose first start on the Mac
    stopped in the scoreboard on 2 December 2026). From the Lean project's sources; no service call and no model.
    The scoreboard speaks of cells and of the cell-by-cell price (no rule for a cell is supplied), and its numbers
    are those of 2^100 cells."""
    from tests.test_surface import PROJECT

    if PROJECT is None or not (PROJECT / "CompactCheck" / "SpecReal.lean").is_file():
        pytest.skip("needs the Lean project's sources with networks on real inputs (policy v20)")
    from core.archive import RunDir
    from core.loop import select_networks
    from core.open_lane import workflow
    from core.open_lane.prompt import build_open_lane_prompt
    from core.open_lane.session import Session
    from core.run_config import merge, read_run_config_file

    raw = read_run_config_file(REPO / "config" / "pilot" / "rnn-2nd-argmax10-real-ptl-1.yaml")
    raw.update(backend="fake", runs_dir=str(tmp_path / "runs"), sandbox="auto")
    raw["open_lane"] = {**raw["open_lane"], "lean_project": str(PROJECT), "work_dir": str(tmp_path / "work"), "fake_scripts": []}
    cfg = merge(raw)
    assert cfg["open_lane"]["inputs"] == "real" and cfg["metric"] == "cost_of_finishing"
    folder = load_model_folder(REPO / cfg["model"])
    entries = select_networks(folder, cfg)
    assert [(e["id"], e["n_inputs"]) for e in entries] == [(RUN, N)]
    e = entries[0]
    run = RunDir(tmp_path / "runs", cfg["run_id"])
    run.create(cfg)
    workflow.record(run.path, cfg)
    run.round_path(0).mkdir(parents=True)
    run.mark_done(0)  # no baseline record: nothing is run on 2^100 cells
    monkeypatch.setattr(Session, "_service", lambda self, args, timeout_s: {"ok": True, "messages": ""})
    first = build_open_lane_prompt(cfg, folder, entries, run, 1)
    flat = " ".join(first.part1.split())
    assert "95.310%" in flat and f"{N:,} cells" in flat and "def CellsBound" in first.part1
    assert "Score: 1.000 (cost of finishing; the cell-by-cell price is 1.000)" in first.part2
    assert f"B = {e['B']:,}" in first.part2 and "brute force" not in first.part2
    run.round_path(1).mkdir(parents=True, exist_ok=True)
    run.append_archive([_scored(e, N // 8, 5_000_000)])
    run.mark_done(1)
    second = build_open_lane_prompt(cfg, folder, entries, run, 2)
    left = e["real_correct"] - N // 8
    ratio = e["B"] / (5_000_000 + left * 5865)
    assert 1.20 < ratio < 1.22
    assert f"Score: {ratio:.3f} (cost of finishing; the cell-by-cell price is 1.000)" in second.part2
    assert f"certifying {N // 8:,} of the {e['real_correct']:,} right cells (estimated)" in second.part2
    assert f"plus {left:,} cells at the cell-by-cell price at 5,865 each" in second.part2
