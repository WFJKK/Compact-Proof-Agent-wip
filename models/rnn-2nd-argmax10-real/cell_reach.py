"""How far the rule for one cell reaches on a network of this architecture on real inputs, in floats:

    python3 models/rnn-2nd-argmax10-real/cell_reach.py [--folder F] [--network ID] [--cells 200000] [--seed 0]

Cells are drawn evenly, which is with the probability they carry (every cell has the same). For the drawn cells
it prints the share of all drawn cells

    the rule runs on   no end bin (the first and the last bin are unbounded) and one label for all its inputs
    the rule accepts   interval arithmetic from the cell's box (the table's bounds of its cut points) leaves the
                       label's logit above every other: what the Lean service's rule for one cell computes
                       (CostM.rcell there), here in float64 without outward rounding
    linear and right   every hidden unit keeps its sign at every corner of the box at every step, so the network
                       is linear on the box, and the label's logit is above the others at every corner: such a
                       cell is right at every one of its inputs (2 ** positions corners; --corners 0 skips it)
    right at points    the network is right at the corners and at --points random inputs of the box: no proof
                       can count a cell that fails this
    affine accepts     affine arithmetic from the cell's box leaves the label's logit above every other: each
                       hidden unit is kept as a number plus a multiple of each input's place in its bin, and a
                       ReLU whose sign is not settled on the box adds one term of its own (the usual relaxation,
                       y = lam * x + mu +- mu with lam = u / (u - l), mu = -lam * l / 2). What a rule for one
                       cell that keeps the units' dependence on the inputs would accept; not in the Lean library.
                       Also the multiply-adds of that computation, a floor for what such a rule would cost.

A float computation for a person to read, not a proof and not what a run uses: the Lean service decides in exact
arithmetic. Its test scripts/test_real_inputs.py compares the rule's verdicts with a float computation like this
one on 300 cells of a 3-number network (all agree).
"""

from __future__ import annotations

import argparse
import itertools
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from core.model_folder import load_model_folder  # noqa: E402
from core.zoo import load_weights, networks  # noqa: E402


def drawn_cells(bins: int, positions: int, cells: int, seed: int):
    """Evenly drawn cells, which of them the rule runs on, and those cells' labels."""
    rng = np.random.default_rng(seed)
    c = rng.integers(0, bins, size=(cells, positions))
    top = -np.sort(-c, axis=1)
    one_label = (top[:, 0] > top[:, 1]) & (top[:, 1] > top[:, 2]) if positions > 2 else top[:, 0] > top[:, 1]
    runs = one_label & (c.min(1) > 0) & (c.max(1) < bins - 1)
    return c[runs], runs, rng


def rule_accepts(w: dict, lo: np.ndarray, hi: np.ndarray, lab: np.ndarray) -> tuple[np.ndarray, list[float]]:
    """Interval arithmetic from the boxes [lo, hi] (cells x positions): which cells the rule accepts, and the mean
    width of a hidden unit's interval after each step."""
    a, R, U = (np.asarray(w[k], np.float64) for k in ("input", "recurrent", "readout"))
    Rp, Rn, Up, Un = np.maximum(R, 0), np.minimum(R, 0), np.maximum(U, 0), np.minimum(U, 0)
    hl = hh = np.zeros((len(lo), len(a)))
    widths = []
    for t in range(lo.shape[1]):
        x, y = lo[:, t:t + 1] * a, hi[:, t:t + 1] * a
        hl, hh = (np.maximum(np.minimum(x, y) + hl @ Rp.T + hh @ Rn.T, 0),
                  np.maximum(np.maximum(x, y) + hh @ Rp.T + hl @ Rn.T, 0))
        widths.append(float(np.mean(hh - hl)))
    zl, zh = hl @ Up.T + hh @ Un.T, hh @ Up.T + hl @ Un.T
    rows = np.arange(len(lo))
    own = zl[rows, lab]
    zh[rows, lab] = -np.inf
    return own > zh.max(1), widths


def affine_accepts(w: dict, lo: np.ndarray, hi: np.ndarray, lab: np.ndarray) -> tuple[np.ndarray, float]:
    """Affine arithmetic from the boxes [lo, hi] (cells x positions): which cells it accepts, and the mean number
    of multiply-adds a cell takes (the terms a unit carries times the products that touch them)."""
    a, R, U = (np.asarray(w[k], np.float64) for k in ("input", "recurrent", "readout"))
    m, n = lo.shape
    d = len(a)
    mid, rad = (lo + hi) / 2, (hi - lo) / 2
    c = np.zeros((m, d))
    G = np.zeros((m, d, n + n * d))  # a column per input, then one per unit and step for its ReLU's own term
    ops = np.zeros(m)
    live = np.zeros(m)  # columns in use
    for t in range(n):
        c = mid[:, t:t + 1] * a + c @ R.T
        G = np.einsum("ij,mjk->mik", R, G)
        G[:, :, t] += rad[:, t:t + 1] * a
        ops += d * d * (1 + live) + 2 * d
        live += 1
        r = np.abs(G).sum(2)
        ops += d * live
        l, u = c - r, c + r
        dead, cut = u <= 0, (l < 0) & (u > 0)
        lam = np.where(cut, u / np.where(cut, u - l, 1.0), np.where(dead, 0.0, 1.0))
        mu = np.where(cut, -lam * l / 2, 0.0)
        c = lam * c + mu
        G = lam[:, :, None] * G
        G[:, np.arange(d), n + t * d + np.arange(d)] = mu
        ops += cut.sum(1) * (live + 4)
        live += cut.sum(1)
    zc, zG = c @ U.T, np.einsum("ij,mjk->mik", U, G)
    ops += U.shape[0] * d * (1 + live) + (U.shape[0] - 1) * (live + 1)
    rows = np.arange(m)
    gap = (zc[rows, lab][:, None] - zc) - np.abs(zG[rows, lab][:, None, :] - zG).sum(2)
    gap[rows, lab] = np.inf
    return gap.min(1) > 0, float(ops.mean())


def forward(w: dict, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """The logits at the inputs x (cells x positions), and every hidden unit's number before its ReLU, per step."""
    a, R, U = (np.asarray(w[k], np.float64) for k in ("input", "recurrent", "readout"))
    h = np.zeros((len(x), len(a)))
    pre = []
    for t in range(x.shape[1]):
        p = x[:, t:t + 1] * a + h @ R.T
        pre.append(p)
        h = np.maximum(p, 0)
    return h @ U.T, np.stack(pre, 1)


def right_at(w: dict, x: np.ndarray, lab: np.ndarray) -> np.ndarray:
    z, _ = forward(w, x)
    rows = np.arange(len(x))
    own = z[rows, lab].copy()
    z[rows, lab] = -np.inf
    return own > z.max(1)


def measure(folder, network: str, cells: int, seed: int, points: int, corners: int) -> dict:
    entry = next(n for n in networks(folder, split=None) if n["id"] == network)
    w = load_weights(folder, network, allow_held_out=True)
    space = folder.input_space(entry["setting"])
    bins, positions = space[0], len(space)
    c, runs, rng = drawn_cells(bins, positions, cells, seed)
    lab = np.argsort(-c, axis=1, kind="stable")[:, 1]
    lo = np.asarray(w["bin_lo"], np.float64)[c - 1]
    hi = np.asarray(w["bin_hi"], np.float64)[c]
    rule, widths = rule_accepts(w, lo, hi, lab)
    out = {"network": network, "cells": cells, "runs": int(runs.sum()), "rule": int(rule.sum()), "widths": widths}
    sub = np.arange(len(c)) if corners < 0 else np.arange(min(len(c), corners))  # the corner test's cells
    if len(sub):
        at_corners = np.ones(len(sub), bool)
        pos = np.ones((len(sub), positions, len(w["input"])), bool)
        neg = pos.copy()
        for corner in itertools.product((False, True), repeat=positions):
            x = np.where(np.array(corner), hi[sub], lo[sub])
            z, pre = forward(w, x)
            pos &= pre >= 0
            neg &= pre <= 0
            rows = np.arange(len(sub))
            own = z[rows, lab[sub]].copy()
            z[rows, lab[sub]] = -np.inf
            at_corners &= own > z.max(1)
        linear = (pos | neg).all((1, 2)) & at_corners
        inside = at_corners.copy()
        for _ in range(points):
            inside &= right_at(w, lo[sub] + (hi[sub] - lo[sub]) * rng.random((len(sub), positions)), lab[sub])
        affine, affine_ops = affine_accepts(w, lo[sub], hi[sub], lab[sub])
        out.update(tested=len(sub), linear=int(linear.sum()), points=int(inside.sum()),
                   rule_of_tested=int(rule[sub].sum()), rule_not_points=int((rule[sub] & ~inside).sum()),
                   linear_not_points=int((linear & ~inside).sum()),
                   affine=int(affine.sum()), affine_ops=affine_ops, affine_not_points=int((affine & ~inside).sum()),
                   affine_of_points=int((affine & inside).sum()))
    return out


def main(argv=None) -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--folder", type=Path, default=HERE)
    ap.add_argument("--network")
    ap.add_argument("--cells", type=int, default=200_000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--points", type=int, default=64, help="random inputs of each box, beside its corners")
    ap.add_argument("--corners", type=int, default=-1,
                    help="on how many of the cells the rule runs on the corners are tested (-1: all, 0: none)")
    args = ap.parse_args(argv)
    folder = load_model_folder(args.folder)
    if folder.task.ENCODING != "real":
        sys.exit(f"{folder.name} is not a folder of a network on real inputs (task.py ENCODING)")
    nets = [args.network] if args.network else [n["id"] for n in networks(folder, split="dev")]
    for nid in nets:
        m = measure(folder, nid, args.cells, args.seed, args.points, args.corners)
        share = lambda k, of: f"{100 * k / of:.2f}%"  # noqa: E731
        print(f"{nid}: {m['cells']:,} drawn cells")
        print(f"  the rule runs on   {share(m['runs'], m['cells'])}")
        print(f"  the rule accepts   {share(m['rule'], m['cells'])}")
        if "tested" in m:
            scale = m["runs"] / m["tested"] / m["cells"]  # the tested cells stand for all the rule runs on
            print(f"  linear and right   {100 * m['linear'] * scale:.2f}%"
                  f"   ({m['tested']:,} cells tested at their corners)")
            print(f"  right at points    {100 * m['points'] * scale:.2f}%"
                  f"   (the rule accepts {share(m['rule_of_tested'], max(m['points'], 1))} of those cells)")
            print(f"  affine accepts     {100 * m['affine'] * scale:.2f}%"
                  f"   ({share(m['affine_of_points'], max(m['points'], 1))} of the cells right at points; "
                  f"about {m['affine_ops']:,.0f} multiply-adds a cell)")
            print(f"  accepted by the rule, the corner test or affine arithmetic but wrong at a point: "
                  f"{m['rule_not_points']}, {m['linear_not_points']}, {m['affine_not_points']}")
        print("  mean width of a hidden unit's interval after each step: " + " ".join(f"{x:.3g}" for x in m["widths"]))


if __name__ == "__main__":
    main()
