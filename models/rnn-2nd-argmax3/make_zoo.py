"""Write this folder's zoo from ARC's networks (algzoo/), for every size setting and seed:

    python3 models/rnn-2nd-argmax3/make_zoo.py [--settings k1024] [--seeds 0 1 2 3 4] [--folder F]
    python -m core.check.costs models/rnn-2nd-argmax3

Nothing is trained. A network is the grid's values (config.yaml: grid) as the weight `values`, float64, and the
seed's three weights as published, float32 (`input` flattened to its 4 numbers), from the file config.yaml's
`source` names. --folder makes the zoo of another folder of this architecture (tests/rnn2nd_tiny, tests/rnn2nd_k16). Its manifest entry
is the trainer's (core.train.train_zoo) with ARC's file as the source, no loss and no training time, and the
trainer's training key, so that `python -m core.train` finds the network up to date and never retrains it.

Whether the network gets an input right is decided as core.train.float_correct decides it: the label's logit
strictly above every other logit, by the module's own forward pass in the weights' precision (float64). Above
core.train.LARGE_MASK inputs the forward pass runs on the inputs of one first token at a time, with the lookup
`x @ values` as indexing (the same numbers: a one-hot product picks the entry exactly), so that no one-hot
batch of a billion inputs is built; it is checked against the module itself on random inputs first.

The mask itself is stored only up to MASK_INPUTS inputs: compressed, a billion inputs' mask is 6 to 8 MB, and it
serves diagnostics of the fixed rules lane alone, which a run at that size does not use (the open lane reads the
manifest's count). Above that the entry's `correct` is null and core.zoo.correct_mask says so.

Above COUNT_INPUTS inputs (ten numbers of 1,024 values are 2^100 inputs) nothing is listed: the network's
accuracy is the share it gets right of SAMPLES inputs drawn evenly from the grid, with a fixed seed, and the
manifest's `real_correct` is that share of all inputs, an estimate, with the sample beside it (`real_sample`).
The open lane treats the count as a reference that may be inexact (core/open_lane/records.py), and a score that
uses it is an estimate too.

A weight file that exists and holds these weights is kept as it is (its hash stays the manifest's); a mask is
recomputed. Resumable: the manifest is written after every network.
"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path
from statistics import NormalDist

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

import torch  # noqa: E402

from core import inputs  # noqa: E402
from core.model_folder import load_model_folder  # noqa: E402
from core.train import LARGE_MASK, float_correct, training_key  # noqa: E402
from core.util import sha256_file  # noqa: E402
from core.zoo import read_manifest, split_assignment, write_manifest  # noqa: E402

MASK_INPUTS = 1 << 27  # the largest mask stored (not a size of the model)
COUNT_INPUTS = 1 << 31  # the largest space whose inputs are all run (not a size of the model)
SAMPLES = 1 << 24  # inputs drawn for a larger space (not a size of the model)
SAMPLE_BLOCK = 1 << 18  # of them at a time (not a size of the model)
SAMPLE_SEED = 20261201


def grid_values(n_values: int, kind: str) -> np.ndarray:
    """The value each token stands for, as a column (n_values x 1), float64."""
    if kind != "normal_bin_medians":
        raise ValueError(f"unknown grid {kind!r}")
    nd = NormalDist()
    return np.array([[nd.inv_cdf((k + 0.5) / n_values)] for k in range(n_values)], dtype=np.float64)


def network_weights(folder, setting: str, seed: int) -> tuple[dict, Path]:
    sizes = folder.sizes(setting)
    src = folder.path / folder.config["source"].format(seed=seed, **sizes)
    with np.load(src, allow_pickle=False) as z:
        arc = {k: z[k] for k in z.files}
    weights = {
        "values": grid_values(sizes["n_values"], folder.config["grid"]),
        "input": arc["input"].reshape(-1).astype(np.float32),
        "recurrent": arc["recurrent"].astype(np.float32),
        "readout": arc["readout"].astype(np.float32),
    }
    return weights, src


def module_of(folder, setting: str, weights: dict):
    module = folder.build(setting).double()
    module.load_state_dict({k: torch.from_numpy(np.asarray(v, dtype=np.float64)) for k, v in weights.items()})
    module.eval()
    return module


def logits_by_index(module, tokens: np.ndarray) -> torch.Tensor:
    """The module's forward pass with the lookup x @ values done by indexing."""
    numbers = module.values[torch.as_tensor(tokens)]  # (batch, n_ctx, 1): what x @ values gives
    h = torch.relu(numbers[:, 0] * module.input)
    for i in range(1, module.n_ctx):
        h = torch.relu(numbers[:, i] * module.input + h @ module.recurrent.T)
    return h @ module.readout.T


def strictly_right(logits: torch.Tensor, labels: np.ndarray) -> np.ndarray:
    lg = logits.numpy()
    rows = np.arange(len(lg))
    own = lg[rows, labels]
    others = lg.copy()
    others[rows, labels] = -np.inf
    return own > others.max(axis=1)


def correct_mask(folder, setting: str, module) -> np.ndarray:
    space = folder.input_space(setting)
    sizes = folder.sizes(setting)
    if inputs.n_inputs(space) <= LARGE_MASK:
        return float_correct(folder, setting, module)
    rng = np.random.default_rng(0)
    toks = inputs.random_inputs(space, 4096, rng)
    with torch.no_grad():
        a = module(folder.encode(toks, setting).double())
        b = logits_by_index(module, toks)
    if not torch.equal(a, b):
        raise RuntimeError("the forward pass by indexing differs from the module's")
    rest = inputs.all_inputs(space[1:])
    out = np.zeros(inputs.n_inputs(space), dtype=bool)
    with torch.no_grad():
        for t in range(space[0]):
            toks = np.concatenate([np.full((len(rest), 1), t, dtype=np.int64), rest], axis=1)
            labels = np.asarray(folder.task.label(toks, sizes), dtype=np.int64)
            out[t * len(rest):(t + 1) * len(rest)] = strictly_right(logits_by_index(module, toks), labels)
    return out


def sampled_right(folder, setting: str, module, samples: int = SAMPLES, seed: int = SAMPLE_SEED) -> int:
    """How many of `samples` inputs drawn evenly from the space the network gets right."""
    space = folder.input_space(setting)
    sizes = folder.sizes(setting)
    rng = np.random.default_rng(seed)
    toks = inputs.random_inputs(space, 4096, rng)
    with torch.no_grad():
        if not torch.equal(module(folder.encode(toks, setting).double()), logits_by_index(module, toks)):
            raise RuntimeError("the forward pass by indexing differs from the module's")
    right, left = 0, samples
    with torch.no_grad():
        while left:
            toks = inputs.random_inputs(space, min(left, SAMPLE_BLOCK), rng)
            labels = np.asarray(folder.task.label(toks, sizes), dtype=np.int64)
            right += int(strictly_right(logits_by_index(module, toks), labels).sum())
            left -= len(toks)
    return right


def same_weights(path: Path, weights: dict) -> bool:
    if not path.exists():
        return False
    with np.load(path, allow_pickle=False) as z:
        return set(z.files) == set(weights) and all(
            z[k].dtype == weights[k].dtype and np.array_equal(z[k], weights[k]) for k in weights)


def main(argv=None) -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--settings", nargs="*")
    ap.add_argument("--seeds", nargs="*", type=int)
    ap.add_argument("--folder", type=Path, default=HERE)
    args = ap.parse_args(argv)
    folder = load_model_folder(args.folder)
    split = split_assignment(folder)
    manifest = read_manifest(folder)
    manifest["model"] = folder.name
    by_id = {n["id"]: n for n in manifest.get("networks", [])}
    folder.zoo_dir().mkdir(parents=True, exist_ok=True)
    for setting in args.settings or folder.setting_names():
        for seed in args.seeds if args.seeds is not None else folder.config["seeds"]:
            t0 = time.time()
            nid = folder.network_id(setting, seed)
            weights, src = network_weights(folder, setting, seed)
            wpath = folder.zoo_dir() / f"{nid}.npz"
            if not same_weights(wpath, weights):
                np.savez(wpath, **weights)
            n_inputs = folder.n_inputs(setting)
            if n_inputs > COUNT_INPUTS:
                right = sampled_right(folder, setting, module_of(folder, setting, weights))
                sample = {"inputs": SAMPLES, "right": right, "seed": SAMPLE_SEED,
                          "standard_error": float(np.sqrt(right * (SAMPLES - right) / SAMPLES) / SAMPLES)}
                real_correct, real_accuracy, correct = n_inputs * right // SAMPLES, right / SAMPLES, None
            else:
                correct = correct_mask(folder, setting, module_of(folder, setting, weights))
                sample, real_correct, real_accuracy = None, int(correct.sum()), float(correct.mean())
            if correct is None or len(correct) > MASK_INPUTS:
                cpath = None
            elif len(correct) > LARGE_MASK:
                cpath = folder.zoo_dir() / f"{nid}.correct.npz"
                np.savez_compressed(cpath, correct=correct)
            else:
                cpath = folder.zoo_dir() / f"{nid}.correct.npy"
                np.save(cpath, correct)
            old = by_id.get(nid, {})
            sha = sha256_file(wpath)
            entry = {
                "id": nid,
                "setting": setting,
                "seed": seed,
                "split": split[(setting, seed)],
                "weights": wpath.name,
                "sha256": sha,
                "correct": None if cpath is None else cpath.name,
                "n_inputs": n_inputs,
                "real_correct": real_correct,
                "real_accuracy": real_accuracy,
                **({"real_sample": sample} if sample else {}),
                "final_loss": None,
                "training_key": training_key(folder, setting, seed),
                "train_seconds": None,
                "source": {"file": str(src.relative_to(folder.path)), "sha256": sha256_file(src),
                           "grid": folder.config["grid"]},
                # E and B depend on the shapes alone: kept unless the weight file changed (core.check.costs fills them)
                "E": old.get("E") if old.get("sha256") == sha else None,
                "B": old.get("B") if old.get("sha256") == sha else None,
            }
            by_id[nid] = entry
            manifest["networks"] = sorted(by_id.values(), key=lambda n: (n["setting"], n["seed"]))
            write_manifest(folder, manifest)
            print(f"{nid}: right on {entry['real_correct']:,} of {entry['n_inputs']:,} "
                  f"({100 * entry['real_accuracy']:.4f}%" + (f", from {SAMPLES:,} drawn inputs" if sample else "") +
                  f"), {entry['split']}, {time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    main()
