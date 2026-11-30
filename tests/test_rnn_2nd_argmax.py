"""The second-largest of 3 numbers on ARC's recurrent networks, on a grid (models/rnn-2nd-argmax3, and for tests
tests/rnn2nd_k16 and tests/rnn2nd_tiny): the task, the interval checker's ReLU, the zoos made from ARC's files, and
brute force at 16 and 4 values."""

import itertools
from pathlib import Path
from statistics import NormalDist

import numpy as np
import pytest
import torch

from core.check.checker import brute_force_proof, check_proof
from core.check.interval import IT, relu
from core.model_folder import load_model_folder
from core.train import training_key
from core.util import sha256_file
from core.zoo import load_module, load_weights, network_entry, networks

REPO = Path(__file__).resolve().parent.parent
MODEL = REPO / "models" / "rnn-2nd-argmax3"
TINY = REPO / "tests" / "rnn2nd_tiny"
K16 = REPO / "tests" / "rnn2nd_k16"


@pytest.fixture(scope="module")
def folder():
    return load_model_folder(MODEL)


@pytest.fixture(scope="module")
def tiny():
    return load_model_folder(TINY)


@pytest.fixture(scope="module")
def k16():
    return load_model_folder(K16)


def _second(x):
    """The definition, position by position: sorted by token, largest first, ties by position."""
    return sorted(range(len(x)), key=lambda p: (-x[p], p))[1]


def test_the_label_is_the_second_position_largest_first_ties_by_position(folder):
    sizes = folder.sizes("k1024")
    toks = np.array(list(itertools.product(range(5), repeat=3)))
    assert list(folder.task.label(toks, sizes)) == [_second(list(x)) for x in toks]
    assert folder.task.label(np.array([[5, 9, 2], [5, 5, 2], [1, 7, 7], [3, 3, 3]]), sizes).tolist() == [0, 1, 2, 1]


def test_constant_label_is_right_and_fires_where_every_order_is_fixed(folder):
    sizes = folder.sizes("k1024")
    rng = np.random.default_rng(0)
    fired = 0
    for _ in range(3000):
        ranges = [tuple(int(v) for v in sorted(rng.integers(0, 16, 2))) for _ in range(3)]
        label = folder.task.constant_label(ranges, sizes)
        inside = np.array(list(itertools.product(*[range(lo, hi + 1) for lo, hi in ranges])))
        labels = set(folder.task.label(inside, sizes).tolist())
        if label is not None:
            fired += 1
            assert labels == {label}, (ranges, label, labels)
        orders = {tuple(sorted(range(3), key=lambda p: (-x[p], p))) for x in inside}
        if len(orders) == 1:
            assert label is not None, ranges  # one order for the whole box: the test sees it
    assert fired > 100


def test_relu_encloses_every_sampled_result():
    rng = np.random.default_rng(1)
    lo = rng.integers(-50, 50, 200)
    hi = lo + rng.integers(0, 30, 200)
    y = relu(IT(np.array(lo.tolist(), dtype=object), np.array(hi.tolist(), dtype=object), -3))
    assert not y.is_exact and y.exp == -3
    for j in range(200):
        for v in np.linspace(lo[j], hi[j], 7):
            assert y.lo[j] <= max(v, 0) <= y.hi[j]
    e = relu(IT.exact(np.array([-3, 0, 4], dtype=object), 2))
    assert e.is_exact and e.lo.tolist() == [0, 0, 4] and e.exp == 2


@pytest.mark.parametrize("which", ["folder", "tiny", "k16"])
def test_the_zoo_is_arcs_weights_on_the_grid(which, request):
    f = request.getfixturevalue(which)
    for n in networks(f, split=None):
        w = load_weights(f, n["id"], allow_held_out=True)
        src = f.path / n["source"]["file"]
        assert sha256_file(src) == n["source"]["sha256"]
        with np.load(src, allow_pickle=False) as z:
            assert np.array_equal(w["input"], z["input"].reshape(-1)) and w["input"].dtype == np.float32
            assert np.array_equal(w["recurrent"], z["recurrent"]) and np.array_equal(w["readout"], z["readout"])
        K = f.sizes(n["setting"])["n_values"]
        grid = np.array([NormalDist().inv_cdf((k + 0.5) / K) for k in range(K)])
        assert w["values"].dtype == np.float64 and np.array_equal(w["values"][:, 0], grid)
        assert n["training_key"] == training_key(f, n["setting"], n["seed"])  # core.train finds them up to date
        # E: the weights; B: E and one forward pass of 81 per input (cost-v4)
        assert n["n_inputs"] == K ** 3 and n["E"] == K + 32 and n["B"] == n["E"] + n["n_inputs"] * 81


def test_the_split_and_the_networks(folder):
    nets = networks(folder, split=None)
    assert sorted((n["setting"], n["seed"]) for n in nets) == [("k1024", k) for k in range(5)]
    assert {(n["setting"], n["seed"]) for n in nets if n["split"] == "held_out"} == {("k1024", 1)}
    best = max((n for n in nets if n["setting"] == "k1024"), key=lambda n: n["real_correct"])
    assert best["seed"] == 0 and 0.984 < best["real_accuracy"] < 0.985


def test_the_module_is_the_recurrence(k16):
    nid = "rnn2nd_k16-v16-s0"
    m, w = load_module(k16, nid), load_weights(k16, nid)
    toks = np.array(list(itertools.product(range(16), repeat=3)))
    with torch.no_grad():
        ours = m(k16.encode(toks, "v16").double()).numpy()
    v, a = w["values"][:, 0], w["input"].astype(np.float64)
    R, U = w["recurrent"].astype(np.float64), w["readout"].astype(np.float64)
    h = np.zeros((len(toks), 4))
    for t in range(3):
        h = np.maximum(np.outer(v[toks[:, t]], a) + h @ R.T, 0.0)
    assert np.allclose(ours, h @ U.T, rtol=0, atol=1e-12)


@pytest.mark.parametrize("which,nid,right", [("k16", "rnn2nd_k16-v16-s0", 3619),
                                             ("tiny", "rnn2nd_tiny-v4-s0", 24)])
def test_brute_force_certifies_what_the_float_network_gets_right_at_length_B(which, nid, right, request):
    f = request.getfixturevalue(which)
    e = network_entry(f, nid)
    r = check_proof(brute_force_proof(f, nid), f, nid)
    assert r["status"] == "ok" and r["certified"] == e["real_correct"] == right and r["length"] == e["B"]
