"""models/rnn-2nd-argmax10: ARC's 432-weight networks for the second-largest of 10 numbers, on the grid of 1,024
values. The architecture, the task and the grid are models/rnn-2nd-argmax3's (tests/test_rnn_2nd_argmax.py); what
is new is a space of 2^100 inputs, which nothing lists: the count of right inputs is an estimate from drawn ones."""

import importlib.util
from pathlib import Path
from statistics import NormalDist

import numpy as np
import torch

from core.model_folder import load_model_folder
from core.train import training_key
from core.util import sha256_file
from core.zoo import load_module, load_weights, networks

REPO = Path(__file__).resolve().parent.parent
MODEL = REPO / "models" / "rnn-2nd-argmax10"
K16 = REPO / "tests" / "rnn2nd_k16"
N, RUN = 1024 ** 10, "rnn-2nd-argmax10-k1024-s5"


def _make_zoo():
    spec = importlib.util.spec_from_file_location("make_zoo_rnn", REPO / "models" / "rnn-2nd-argmax3" / "make_zoo.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_the_zoo_is_arcs_weights_on_the_grid():
    f = load_model_folder(MODEL)
    grid = np.array([NormalDist().inv_cdf((k + 0.5) / 1024) for k in range(1024)])
    for n in networks(f, split=None):
        w = load_weights(f, n["id"], allow_held_out=True)
        src = f.path / n["source"]["file"]
        assert sha256_file(src) == n["source"]["sha256"]
        with np.load(src, allow_pickle=False) as z:
            assert np.array_equal(w["input"], z["input"].reshape(-1)) and w["input"].shape == (16,)
            assert np.array_equal(w["recurrent"], z["recurrent"]) and np.array_equal(w["readout"], z["readout"])
        assert w["values"].dtype == np.float64 and np.array_equal(w["values"][:, 0], grid)
        assert n["training_key"] == training_key(f, n["setting"], n["seed"])  # core.train finds them up to date
        # E: the 1,024 values and the 432 weights; B: E and one forward pass of 2,947 per input (cost-v4)
        assert n["n_inputs"] == N and n["E"] == 1024 + 432 and n["B"] == n["E"] + N * 2947


def test_the_count_of_right_inputs_is_an_estimate_from_drawn_inputs():
    f = load_model_folder(MODEL)
    nets = networks(f, split=None)
    assert sorted(n["seed"] for n in nets) == [0, 1, 2, 3, 4, 5]
    assert {n["seed"] for n in nets if n["split"] == "held_out"} == {1}
    for n in nets:
        s = n["real_sample"]
        assert s["inputs"] == 1 << 24 and n["correct"] is None  # no mask: nothing lists 2^100 inputs
        assert n["real_accuracy"] == s["right"] / s["inputs"] and n["real_correct"] == N * s["right"] // s["inputs"]
        assert 0 < s["standard_error"] < 1e-4
    best = max(nets, key=lambda n: n["real_correct"])
    assert best["id"] == RUN and 0.951 < best["real_accuracy"] < 0.953  # the network of ARC's challenge, the run's


def test_drawing_inputs_estimates_the_count_a_listing_gives():
    """On a space that can be listed (3 numbers of 16 values: 4,096 inputs, 3,619 right) the share of drawn
    inputs the network gets right is the listed share, within what a sample of that size allows."""
    mz = _make_zoo()
    k16 = load_model_folder(K16)
    module = mz.module_of(k16, "v16", load_weights(k16, "rnn2nd_k16-v16-s0"))
    samples, p = 200_000, 3619 / 4096
    right = mz.sampled_right(k16, "v16", module, samples=samples, seed=1)
    assert abs(right / samples - p) < 5 * (p * (1 - p) / samples) ** 0.5
    assert mz.sampled_right(k16, "v16", module, samples=samples, seed=1) == right  # a fixed seed


def test_the_module_is_the_recurrence_on_ten_numbers():
    f = load_model_folder(MODEL)
    m, w = load_module(f, RUN), load_weights(f, RUN)
    toks = np.random.default_rng(0).integers(0, 1024, size=(200, 10))
    with torch.no_grad():
        ours = m(f.encode(toks, "k1024").double()).numpy()
    v, a = w["values"][:, 0], w["input"].astype(np.float64)
    R, U = w["recurrent"].astype(np.float64), w["readout"].astype(np.float64)
    h = np.zeros((len(toks), 16))
    for t in range(10):
        h = np.maximum(np.outer(v[toks[:, t]], a) + h @ R.T, 0.0)
    assert ours.shape == (200, 10) and np.allclose(ours, h @ U.T, rtol=0, atol=1e-10)
    labels = f.task.label(toks, f.sizes("k1024"))
    assert np.array_equal(labels, np.argsort(-toks, axis=1, kind="stable")[:, 1])
