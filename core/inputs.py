"""Input spaces: every model's inputs are sequences of discrete values.

An input space is a list giving the number of values each position can take.
Inputs are represented as integer arrays of shape (N, positions).

A model on real inputs (encoding "real") reads one real number per position, each from the standard
normal distribution. Its input space is then the bins of a cell: a position's number line is cut into
`space[p]` bins of equal probability (the cut points are the normal's quantiles), and an input of the
space is a cell, one bin per position. A proof about such a model counts cells (the Lean service,
docs/REAL_INPUTS.md there). Where the module is run on a cell, it reads the medians of the cell's bins
(`encode`); real inputs themselves come from `normal_inputs`.
"""

from __future__ import annotations

import functools
import math
from fractions import Fraction
from statistics import NormalDist

import numpy as np

SUPPORTED_ENCODINGS = ("one_hot", "real")


def n_inputs(space: list[int]) -> int:
    return math.prod(space)


def all_inputs(space: list[int]) -> np.ndarray:
    """Every input in lexicographic order, shape (n_inputs, positions)."""
    grids = np.meshgrid(*[np.arange(v) for v in space], indexing="ij")
    return np.stack([g.reshape(-1) for g in grids], axis=1).astype(np.int64)


def input_index(tokens: np.ndarray, space: list[int]) -> np.ndarray:
    """Position of each input in the lexicographic order of all_inputs."""
    idx = np.zeros(len(tokens), dtype=np.int64)
    for p, v in enumerate(space):
        idx = idx * v + tokens[:, p]
    return idx


def random_inputs(space: list[int], n: int, rng: np.random.Generator) -> np.ndarray:
    cols = [rng.integers(0, v, size=n) for v in space]
    return np.stack(cols, axis=1).astype(np.int64)


@functools.lru_cache(maxsize=16)
def _medians(n_bins: int) -> tuple:
    nd = NormalDist()
    return tuple(nd.inv_cdf((k + 0.5) / n_bins) for k in range(n_bins))


def bin_medians(n_bins: int) -> np.ndarray:
    """The median of each of n_bins bins of equal probability of the standard normal distribution, float64:
    bin k holds the numbers whose probability below lies between k / n_bins and (k + 1) / n_bins."""
    return np.array(_medians(int(n_bins)), dtype=np.float64)


# The test a table of cut points must pass (the Lean service's NormalTable.lean, `entryOk`), in exact fractions:
# with G(t) the integral of exp(-s^2 / 2) from 0 to t, the partial sums of its series bound it from below (2m
# terms) and above (2m + 1 terms) for t >= 0, and pi lies between these two (Mathlib's 20 decimals).
_PI_LOW = Fraction(314159265358979323846, 10**20)
_PI_UP = Fraction(314159265358979323847, 10**20)
_TERMS = 20


def _series(t: Fraction, n: int) -> Fraction:
    total, term = Fraction(0), t  # term = (-1)^k t^(2k+1) / (2^k k!)
    for k in range(n):
        total += term / (2 * k + 1)
        term = -term * t * t / (2 * (k + 1))
    return total


def _upper_ok(t: Fraction, p: Fraction) -> bool:
    low = _series(t, 2 * _TERMS)
    return t >= 0 and low >= 0 and 2 * _PI_UP * p * p <= low * low


def _lower_ok(t: Fraction, p: Fraction) -> bool:
    return t <= 0 or _series(t, 2 * _TERMS + 1) ** 2 <= 2 * _PI_LOW * p * p


@functools.lru_cache(maxsize=4)
def _cut_table(n_bins: int) -> tuple:
    def f32(x) -> Fraction:
        return Fraction(float(np.float32(x)))

    up, down = np.float32(np.inf), np.float32(-np.inf)
    lo, hi = [None] * n_bins, [None] * n_bins
    nd = NormalDist()
    for j in range((n_bins + 1) // 2, n_bins):
        p = Fraction(j, n_bins) - Fraction(1, 2)
        if p == 0:
            lo[j] = hi[j] = np.float32(0.0)
            continue
        a = b = np.float32(nd.inv_cdf(j / n_bins))
        while not _lower_ok(f32(a), p):
            a = np.nextafter(a, down)
        while _lower_ok(f32(np.nextafter(a, up)), p):
            a = np.nextafter(a, up)
        while not _upper_ok(f32(b), p):
            b = np.nextafter(b, up)
        while _upper_ok(f32(np.nextafter(b, down)), p):
            b = np.nextafter(b, down)
        lo[j], hi[j] = a, b
    for j in range(1, n_bins):
        if lo[j] is None:  # below the middle: the mirror image of the bound above it
            lo[j], hi[j] = -hi[n_bins - j], -lo[n_bins - j]
    return tuple(lo[1:]), tuple(hi[1:])


def normal_cut_table(n_bins: int) -> tuple[np.ndarray, np.ndarray]:
    """Bounds of the cut points of n_bins bins of equal probability of the standard normal distribution, float32:
    lo[j - 1] <= q_j <= hi[j - 1] for j = 1 .. n_bins - 1, where q_j is the number below which the probability is
    j / n_bins. As the Lean service's scripts/normal_table.py makes it: for each cut point the largest float32
    that passes the lower half of the service's test and the smallest that passes the upper half, computed in
    exact fractions (0 for the middle cut point; below the middle the mirror image of the bound above). A table is
    evidence of nothing by itself: the service runs its test in Lean before it relies on one."""
    lo, hi = _cut_table(int(n_bins))
    return np.array(lo, dtype=np.float32), np.array(hi, dtype=np.float32)


def normal_inputs(positions: int, n: int, rng: np.random.Generator) -> np.ndarray:
    """n real inputs of a model on real inputs, shape (n, positions), float64: independent standard normal numbers."""
    return rng.standard_normal((n, positions))


def real_tensor(x: np.ndarray):
    """The module input for a batch of real inputs (n, positions): one number per position, shape (n, positions, 1),
    float64."""
    import torch

    return torch.as_tensor(np.asarray(x, dtype=np.float64)).unsqueeze(-1)


def encode(tokens: np.ndarray, space: list[int], encoding: str):
    """The module input for a batch of inputs (a float torch tensor). With encoding "real" an input is a cell, and
    the module reads the medians of its bins (bin_medians), shape (batch, positions, 1)."""
    import torch

    if encoding not in SUPPORTED_ENCODINGS:
        raise ValueError(f"unsupported encoding {encoding!r}; supported: {SUPPORTED_ENCODINGS}")
    if len(set(space)) != 1:
        raise ValueError(f"{encoding} encoding needs the same number of values at every position")
    if encoding == "real":
        medians = bin_medians(space[0])
        return real_tensor(medians[np.asarray(tokens, dtype=np.int64)]).float()
    t = torch.as_tensor(np.asarray(tokens, dtype=np.int64))
    return torch.nn.functional.one_hot(t, num_classes=space[0]).float()
