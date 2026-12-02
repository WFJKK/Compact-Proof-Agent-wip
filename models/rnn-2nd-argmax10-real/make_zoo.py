"""Write this folder's zoo from ARC's networks (algzoo/), for every size setting and seed:

    python3 models/rnn-2nd-argmax10-real/make_zoo.py [--settings k1024] [--seeds 0 1 2 3 4 5] [--folder F]
    python -m core.check.costs models/rnn-2nd-argmax10-real

Nothing is trained. A network is the seed's three weights as published, float32 (`input` flattened to its
numbers), from the file config.yaml's `source` names, and the table of bounds of the cut points of the size
setting's n_bins bins (core.inputs.normal_cut_table) as bin_lo and bin_hi, float32. --folder makes the zoo of
another folder of this architecture on real inputs (tests/rnn2nd_real_tiny). Its manifest entry is the trainer's
(core.train.train_zoo) with ARC's file as the source, no loss and no training time, and the trainer's training
key, so that `python -m core.train` finds the network up to date and never retrains it.

Whether the network answers a real input right is decided as core.train.float_correct decides it for tokens: the
label's logit strictly above every other logit, by the module's own forward pass in float64 (the weights are
float32 numbers, which float64 holds exactly). Real inputs cannot be listed: P(right) is estimated as the share
right of SAMPLES inputs drawn from the standard normal distribution with a fixed seed, and the manifest's
`real_correct` is that share of the n_bins ** n_ctx cells, with the sample beside it (`real_sample`). The open lane
treats the count as a reference that may be inexact (core/open_lane/records.py), and a score that uses it is an
estimate too. No proof reaches it: a cell counts only if every real input in it is answered right, and cells
whose inputs do not all have one label never are. There is no correctness mask (`correct` is null).

A weight file that exists and holds these weights is kept as it is (its hash stays the manifest's). Resumable: the
manifest is written after every network.
"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

import torch  # noqa: E402

from core import inputs  # noqa: E402
from core.model_folder import load_model_folder  # noqa: E402
from core.train import training_key  # noqa: E402
from core.util import sha256_file  # noqa: E402
from core.zoo import read_manifest, split_assignment, write_manifest  # noqa: E402

SAMPLES = 1 << 24  # real inputs drawn per network (not a size of the model)
SAMPLE_BLOCK = 1 << 18  # of them at a time (not a size of the model)
SAMPLE_SEED = 20261202


def network_weights(folder, setting: str, seed: int) -> tuple[dict, Path]:
    sizes = folder.sizes(setting)
    src = folder.path / folder.config["source"].format(seed=seed, **sizes)
    with np.load(src, allow_pickle=False) as z:
        arc = {k: z[k] for k in z.files}
    lo, hi = inputs.normal_cut_table(sizes["n_bins"])
    weights = {
        "input": arc["input"].reshape(-1).astype(np.float32),
        "recurrent": arc["recurrent"].astype(np.float32),
        "readout": arc["readout"].astype(np.float32),
        "bin_lo": lo,
        "bin_hi": hi,
    }
    return weights, src


def module_of(folder, setting: str, weights: dict):
    """The network as its module, in float64."""
    module = folder.build(setting).double()
    module.load_state_dict({k: torch.from_numpy(np.asarray(v, dtype=np.float64)) for k, v in weights.items()})
    module.eval()
    return module


def strictly_right(logits: torch.Tensor, labels: np.ndarray) -> np.ndarray:
    lg = logits.numpy().copy()
    rows = np.arange(len(lg))
    own = lg[rows, labels]
    lg[rows, labels] = -np.inf
    return own > lg.max(axis=1)


def sampled_right(folder, setting: str, module, samples: int = SAMPLES, seed: int = SAMPLE_SEED) -> int:
    """How many of `samples` real inputs drawn from the standard normal distribution the network gets right."""
    sizes = folder.sizes(setting)
    positions = len(folder.input_space(setting))
    rng = np.random.default_rng(seed)
    right, left = 0, samples
    with torch.no_grad():
        while left:
            x = inputs.normal_inputs(positions, min(left, SAMPLE_BLOCK), rng)
            labels = np.asarray(folder.task.label(x, sizes), dtype=np.int64)
            right += int(strictly_right(module(inputs.real_tensor(x)), labels).sum())
            left -= len(x)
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
    ap.add_argument("--samples", type=int, default=SAMPLES)
    args = ap.parse_args(argv)
    folder = load_model_folder(args.folder)
    if folder.task.ENCODING != "real":
        sys.exit(f"{folder.name} is not a folder of a network on real inputs (task.py ENCODING)")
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
            n_cells = folder.n_inputs(setting)
            right = sampled_right(folder, setting, module_of(folder, setting, weights), samples=args.samples)
            sample = {"inputs": args.samples, "right": right, "seed": SAMPLE_SEED, "distribution": "normal",
                      "standard_error": float(np.sqrt(right * (args.samples - right) / args.samples) / args.samples)}
            old = by_id.get(nid, {})
            sha = sha256_file(wpath)
            by_id[nid] = {
                "id": nid,
                "setting": setting,
                "seed": seed,
                "split": split[(setting, seed)],
                "weights": wpath.name,
                "sha256": sha,
                "correct": None,
                "n_inputs": n_cells,
                "real_correct": n_cells * right // args.samples,
                "real_accuracy": right / args.samples,
                "real_sample": sample,
                "final_loss": None,
                "training_key": training_key(folder, setting, seed),
                "train_seconds": None,
                "source": {"file": str(src.relative_to(folder.path)), "sha256": sha256_file(src), "inputs": "real"},
                # E and B depend on the shapes alone: kept unless the weight file changed (core.check.costs fills them)
                "E": old.get("E") if old.get("sha256") == sha else None,
                "B": old.get("B") if old.get("sha256") == sha else None,
            }
            manifest["networks"] = sorted(by_id.values(), key=lambda n: (n["setting"], n["seed"]))
            write_manifest(folder, manifest)
            print(f"{nid}: right on {100 * right / args.samples:.4f}% of {args.samples:,} real inputs drawn from the "
                  f"normal; {by_id[nid]['split']}, {time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    main()
