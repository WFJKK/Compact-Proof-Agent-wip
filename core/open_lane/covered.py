"""The covered function: which inputs a scored proof certifies, as code, and the check of it (8 December 2026).

A scored proof says how many inputs it certifies (C), not which. The rounds after the proof rounds need the
which: a proof that the network is wrong somewhere works on what the best proof left (core.open_lane.stages,
wrongness), and a person reading a run wants to see where a proof stops. So the proof agent of a free run keeps
one file in line with its best scored proof:

    py/covered.py        def covered(inputs): ...

`inputs` is an array of rows, one per input: one token per position, or, on a network that reads real numbers,
one bin index per position (a cell). The answer is one True or False per row: True where the proof certifies
that input (cell). `weights`, `info` and `np` are defined in the file as they are in run_python, and it may
import the other files of py/.

submit_candidate saves the file with a scored proof (`covered.py` in the submission's folder, `save_with`).
The pipeline checks it afterwards, deterministically, and records the verdict (`check`):

- the function is run in the sandbox run_python uses, on every input when there are at most FULL of them and
  otherwise on DRAWN inputs drawn with a fixed seed. Only the marks leave the sandbox. The text that runs is the
  one saved with the proof, and it runs as it ran in its session: as the file py/covered.py among the session's
  py/ files, so a file it reads from beside itself is found, and the files it imports have weights, info and np;
- outside it, the number of marks is compared with the proof's count: equal on every input, and within what
  drawing explains otherwise;
- and every marked input must be one the network answers correctly: by the zoo's stored mask of every input
  where there is one, otherwise by running the network. On real inputs a marked cell is tested at points drawn
  inside it (a cell is right only if every point of it is, so one wrong point settles that it is not).

The verdict is an account for a person and for the next agent. It is never part of a score: a wrong or missing
covered.py costs the proof nothing, and says only that the file is not a description of the proof.

The file is Python, not Lean: Lean certifies how many inputs a proof covers and never sees this function, so
that it marks the same inputs as the proof is tested as above, not proved.

A proof of wrong inputs has the same kind of file (`wrong=True` throughout):

    py/covered_wrong.py  def covered_wrong(inputs): ...

True where that proof proves the input wrong; checked the same way, with the count of wrong inputs the proof
certifies, and every marked input must be one the network answers wrongly. With both files the inputs no proof
settles are code too: those neither function marks (core.open_lane.roles, the supervisor). On real inputs (the
Lean service's policy v25, 10 December 2026) the rows are cells and the proof counts cells wrong at every point:
a marked cell is tested at points drawn inside it, and one point answered correctly settles that it is not wrong.

On real inputs a proof need not count cells: its claim is a bound on a probability, and it may bound the
probability of a set of real inputs that is not made of whole cells (the owner's, 11 December 2026). Such a proof
describes itself by points: the same file defines

    def covered_points(x): ...           (covered_wrong_points in covered_wrong.py)

`x` is an array of real inputs, one number per position, and the answer is True where the proof covers the
input. When the saved text defines it, the check runs it in place of the function on cells, on DRAWN inputs drawn
from the standard normal distribution: the share it marks is compared with the certified share C / T, within what
drawing explains, and every marked input tested must be one the network answers correctly (wrong: wrongly).
"""

from __future__ import annotations

import io
import json
import math
from pathlib import Path

import numpy as np

NAME = "covered.py"
WRONG_NAME = "covered_wrong.py"  # of a proof of wrong inputs
FULL = 1 << 25  # a space of at most this many inputs is checked on every input (the two max-of-4 networks: 2^24)
DRAWN = 1 << 20  # a larger one on this many drawn inputs
CHUNK = 1 << 18  # rows per call of covered()
POINTS = 4  # points drawn inside each marked cell of a network on real inputs
MAX_SOURCE = 200_000  # characters of a covered.py that is kept with a proof
SIGMAS = 5.0  # how far a drawn count may lie from the proof's, in standard deviations
MASK = "mask.npy"
OUT = "covered"


def name_of(wrong: bool = False) -> str:
    return WRONG_NAME if wrong else NAME


def function_of(wrong: bool = False) -> str:
    return "covered_wrong" if wrong else "covered"


def points_of(wrong: bool = False) -> str:
    """The function on real inputs a proof on real inputs may define instead (covered_points, covered_wrong_points)."""
    return "covered_wrong_points" if wrong else "covered_points"


def on_points(source: str, wrong: bool = False) -> bool:
    """Whether the saved text defines the function on real inputs, at the top level."""
    import re

    return re.search(rf"^def {points_of(wrong)}\s*\(", source, re.M) is not None

RECIPE = r'''"""The pipeline's run of a proof's covered function (core.open_lane.covered): the marks, and nothing else."""
import builtins, os, sys, types
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CHUNK = @@CHUNK@@
DRAWN = @@DRAWN@@


def rows(space, start, stop):
    """Inputs start..stop-1 of the space in lexicographic order, the last position running fastest."""
    idx = np.arange(start, stop, dtype=np.int64)
    cols = []
    for v in reversed(space):
        cols.append(idx % v)
        idx = idx // v
    return np.stack(cols[::-1], axis=1)


def make_proof(weights, info, knob):
    home = os.path.join(HERE, "py")  # the session's py/ files, as run_python has them
    given = os.path.join(HERE, "given", "@@NAME@@")  # the function's text as it was saved with the proof
    sys.path.append(home)
    # The saved text runs where it stood in its session, as py/@@NAME@@, and with what run_python gives a file
    # of py/. So a file it reads from beside itself (a table it saved, found through __file__) is found, and the
    # py/ files it imports have weights, info and np too. It ran so when the agent tried it; a check that runs it
    # from another folder fails on a function that is right (the run of 9 December 2026: full_split.json).
    builtins.weights, builtins.info, builtins.np = weights, info, np
    with open(given, encoding="utf-8") as f:
        source = f.read()
    mod = types.ModuleType("@@FUNCTION@@")
    mod.__file__ = os.path.join(home, "@@NAME@@") if os.path.isdir(home) else given
    mod.weights, mod.info, mod.np = weights, info, np
    exec(compile(source, given, "exec"), mod.__dict__)  # an error names the saved text's own lines
    if not callable(getattr(mod, "@@FUNCTION@@", None)):
        raise ValueError("@@NAME@@ defines no function @@FUNCTION@@(inputs)")
    marked = getattr(mod, "@@FUNCTION@@")
    drawn = np.load(os.path.join(HERE, "given", "inputs.npy")) if DRAWN else None
    space = [int(v) for v in info["input_space"]]
    total = len(drawn) if DRAWN else int(np.prod(np.array(space, dtype=object)))
    marks = np.zeros(total, dtype=bool)
    for a in range(0, total, CHUNK):
        b = min(total, a + CHUNK)
        x = drawn[a:b].copy() if DRAWN else rows(space, a, b)
        m = np.asarray(marked(x))
        if m.shape != (b - a,):
            raise ValueError("@@FUNCTION@@(inputs) must return one value per row: got shape %r for %d rows" % (m.shape, b - a))
        marks[a:b] = m.astype(bool)
    np.save(os.path.join(HERE, "out", "@@OUT@@", "@@MASK@@"), np.packbits(marks))
    return {"rows": int(total), "marked": int(marks.sum())}
'''


def prompt_line(real: bool, space: list[int], wrong: bool = False) -> str:
    """The workspace line of a free run's prompt about py/covered.py, or (wrong) about py/covered_wrong.py."""
    if wrong:
        if real:
            rows = f"rows of cells (one bin index per position, 0 to {int(space[0]) - 1:,})"
            unit, many, where = "cell", "cells", "cells drawn at random"
        else:
            rows, unit, many = "rows of inputs (one token per position)", "input", "inputs"
            where = "every input" if math.prod(int(v) for v in space) <= FULL else "inputs drawn at random"
        return (f"- py/{WRONG_NAME}: keep it in line with your best scored proof of wrong {many}. It defines "
                f"covered_wrong(inputs): {rows} in, one True or False per row out, True where that proof proves the {unit} "
                "wrong. `weights`, `info` and `np` are defined in it as in run_python, and it may import your other py/ files. "
                f"submit_candidate saves it with a scored proof of wrong {many}. Afterwards it is run on {where} and compared "
                "with the proof's count and with the network's answers. It describes the proof for the sessions after yours; "
                "it is not part of the score." + (points_line(True) if real else ""))
    if real:
        rows = f"rows of cells (one bin index per position, 0 to {int(space[0]) - 1:,})"
        unit, where = "cell", "cells drawn at random"
    else:
        rows = "rows of inputs (one token per position)"
        unit = "input"
        where = "every input" if math.prod(int(v) for v in space) <= FULL else "inputs drawn at random"
    return (f"- py/{NAME}: keep it in line with your best scored proof. It defines covered(inputs): {rows} in, one True or "
            f"False per row out, True where that proof certifies the {unit}. `weights`, `info` and `np` are defined in it as "
            "in run_python, and it may import your other py/ files. submit_candidate saves it with a scored proof. "
            f"Afterwards it is run on {where} and compared with the proof's count and with the network's answers. It "
            "describes the proof for the sessions after yours; it is not part of the score." + (points_line(False) if real else ""))


def points_line(wrong: bool) -> str:
    """What a proof on real inputs that does not count whole cells writes instead."""
    if wrong:
        return (" A proof that does not count whole cells defines covered_wrong_points(x) in the same file instead: rows of "
                "real inputs (one number per position) in, True where that proof proves the input wrong. It is then run "
                "on real inputs drawn from the standard normal distribution and compared with the certified share W/T and "
                "with the network's answers.")
    return (" A proof that does not count whole cells defines covered_points(x) in the same file instead: rows of real "
            "inputs (one number per position) in, True where that proof covers the input. It is then run on real inputs "
            "drawn from the standard normal distribution and compared with the certified share C/T and with the "
            "network's answers.")


def save_with(py_dir: Path, submission: Path, wrong: bool = False) -> dict:
    """Keep py/covered.py (wrong: py/covered_wrong.py), as it stands, in the folder of a scored submission:
    {saved, why}."""
    name = name_of(wrong)
    src = Path(py_dir) / name
    if src.is_symlink() or not src.is_file():
        return {"saved": False, "why": f"no py/{name}"}
    try:
        text = src.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return {"saved": False, "why": f"py/{name} is not text"}
    if len(text) > MAX_SOURCE:
        return {"saved": False, "why": f"py/{name} is longer than {MAX_SOURCE:,} characters"}
    (Path(submission) / name).write_text(text, encoding="utf-8")
    return {"saved": True, "why": ""}


def drawn_rows(space: list[int], n: int, seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    return np.stack([rng.integers(0, int(v), size=n) for v in space], axis=1).astype(np.int64)


def index_of(rows: np.ndarray, space: list[int]) -> np.ndarray:
    idx = np.zeros(len(rows), dtype=np.int64)
    for p, v in enumerate(space):
        idx = idx * int(v) + rows[:, p]
    return idx


def points_in(cells: np.ndarray, bins: int, points: int, seed: int) -> np.ndarray:
    """`points` real inputs inside each cell: per position a number of the standard normal distribution whose
    bin (of `bins` of equal probability) is the cell's. Shape (cells * points, positions)."""
    from statistics import NormalDist

    rng = np.random.default_rng(seed)
    u = (np.repeat(cells, points, axis=0) + rng.uniform(1e-9, 1 - 1e-9, size=(len(cells) * points, cells.shape[1]))) / bins
    inv = np.vectorize(NormalDist().inv_cdf, otypes=[float])
    return inv(np.clip(u, 1e-15, 1 - 1e-15))


def right_on(folder, entry: dict, x: np.ndarray, batch: int = 8192) -> np.ndarray:
    """Whether the network answers each row correctly, in floating point: the label's logit strictly above
    every other. Rows are inputs: tokens, or real numbers."""
    import torch

    from ..train import module_dtype
    from ..zoo import load_module

    from .. import inputs

    module = load_module(folder, entry["id"])
    sizes = folder.sizes(entry["setting"])
    real = folder.task.ENCODING == "real"  # real rows are the numbers themselves, not cells
    out = np.zeros(len(x), dtype=bool)
    with torch.no_grad():
        for i in range(0, len(x), batch):
            t = x[i:i + batch]
            given = inputs.real_tensor(np.asarray(t, dtype=np.float64)) if real else folder.encode(t, entry["setting"])
            logits = module(given.to(module_dtype(module))).numpy()
            lab = np.asarray(folder.task.label(t, sizes))
            own = logits[np.arange(len(t)), lab]
            logits[np.arange(len(t)), lab] = -np.inf
            out[i:i + batch] = own > logits.max(axis=1)
    return out


def run(cfg: dict, folder, entry: dict, source: str, py_dir: Path | None, rows: np.ndarray | None, sandbox_dir=None,
        run_path: Path | None = None, wrong: bool = False, function: str | None = None) -> tuple[np.ndarray | None, str]:
    """The marks of covered() (wrong: of covered_wrong()) on every input (rows None) or on `rows`, from the sandbox:
    (marks, error)."""
    from ..runner import Limits, run_recipe
    from ..sandbox import choose, protected_paths
    from ..zoo import load_weights

    space = folder.input_space(entry["setting"])
    info = {"sizes": folder.sizes(entry["setting"]), "input_space": space}
    placed = {f"given/{name_of(wrong)}": source.encode("utf-8")}
    if rows is not None:
        buf = io.BytesIO()
        np.save(buf, rows, allow_pickle=False)
        placed["given/inputs.npy"] = buf.getvalue()
    total = len(rows) if rows is not None else math.prod(int(v) for v in space)
    recipe = (RECIPE.replace("@@CHUNK@@", str(CHUNK)).replace("@@DRAWN@@", repr(rows is not None))
              .replace("@@OUT@@", OUT).replace("@@MASK@@", MASK).replace("@@NAME@@", name_of(wrong))
              .replace("@@FUNCTION@@", function or function_of(wrong)))
    limits = Limits.from_config({"time_limit_s": cfg["time_limit_s"], "memory_limit_mb": cfg["memory_limit_mb"],
                                 "max_proof_mb": cfg["max_proof_mb"], "threads_per_recipe": cfg["threads_per_recipe"]})
    sb = choose({"sandbox": cfg["sandbox"], "sandbox_image": cfg.get("sandbox_image", "auto-research-compact-proof-sandbox:1")},
                protected_paths(None, folder, run_path))  # the agent's code sees its own files and nothing of the run
    found: dict[str, bytes] = {}

    def collect(root):  # the marks alone, a plain file, read with no help from the program
        try:
            f = Path(root) / MASK
            if f.is_file() and not f.is_symlink() and f.stat().st_size <= total // 8 + 4096:
                found[MASK] = f.read_bytes()
        except OSError:
            pass

    workspace = Path(py_dir) if py_dir is not None and Path(py_dir).is_dir() else None
    ex = run_recipe(recipe, folder.source(), load_weights(folder, entry["id"]), info, 0.0, limits, sandbox_dir or cfg.get("sandbox_dir"),
                    sandbox=sb, helpers=False, workspace=workspace, inputs=placed, outputs=OUT, collect_outputs=collect)
    if ex.status != "ok":
        return None, f"({ex.status}) {(ex.error or '').strip()[-600:]}"
    try:
        bits = np.load(io.BytesIO(found[MASK]), allow_pickle=False)
        marks = np.unpackbits(bits)[:total].astype(bool)
    except (KeyError, ValueError, OSError):
        return None, "the run left no marks"
    if len(marks) != total:
        return None, "the run left marks for another number of rows"
    return marks, ""


def check(cfg: dict, folder, entry: dict, submission: Path, certified: int, py_dir: Path | None = None, seed: int = 0,
          sandbox_dir=None, full: int = FULL, drawn: int = DRAWN, run_path: Path | None = None, wrong: bool = False) -> dict:
    """The verdict on the covered function saved with a scored proof that certifies `certified` inputs (cells):

      {status: ok | missing | failed, describes: bool, why, how: every input | drawn, rows, marked, certified,
       count_agrees, marked_wrong, tested, estimate}

    `describes` is True when the count agrees and no marked input is one the network gets wrong.

    wrong: the same for the function saved with a proof of wrong inputs (covered_wrong.py), which certifies
    `certified` wrong inputs: `kind` is "wrong", and in place of marked_wrong the verdict has marked_right, the
    marked inputs the network answers correctly, of which there must be none."""
    from ..zoo import ZooError, correct_mask

    name = name_of(wrong)
    out = {"status": "missing", "describes": False, "why": f"no {name} was saved with the proof", "certified": int(certified)}
    if wrong:
        out["kind"] = "wrong"
    src = Path(submission) / name
    if not src.is_file() or src.is_symlink():
        return out
    source = src.read_text(encoding="utf-8", errors="replace")
    space = [int(v) for v in folder.input_space(entry["setting"])]
    total = math.prod(space)
    real = folder.task.ENCODING == "real"
    if real and on_points(source, wrong):
        return _check_points(cfg, folder, entry, source, py_dir, out, certified, total, len(space), seed, sandbox_dir,
                             drawn, run_path, wrong)
    exact = total <= full and not real
    rows = None if exact else drawn_rows(space, drawn, seed)
    marks, error = run(cfg, folder, entry, source, py_dir, rows, sandbox_dir, run_path, wrong=wrong)
    if marks is None:
        return {**out, "status": "failed", "why": f"{name} did not run to the end: {error}"}
    marked = int(marks.sum())
    out.update(status="ok", why="", how="every input" if exact else "drawn", rows=int(len(marks)), marked=marked)
    if exact:
        out["count_agrees"] = marked == int(certified)
        try:
            right = correct_mask(folder, entry["id"])
        except ZooError:
            right = None
        if right is None or len(right) != total:
            from ..inputs import all_inputs

            right = right_on(folder, entry, all_inputs(space))
        if wrong:
            out["marked_right"], out["tested"] = int((marks & right).sum()), marked
        else:
            out["marked_wrong"], out["tested"] = int((marks & ~right).sum()), marked
    else:
        p = int(certified) / total
        out["estimate"] = round(marked / len(marks) * total)
        out["count_agrees"] = abs(marked / len(marks) - p) <= SIGMAS * math.sqrt(max(p * (1 - p), 1 / len(marks)) / len(marks))
        chosen = rows[marks]
        if wrong and real:  # a cell is wrong only if every point of it is: points drawn inside each marked cell
            keep = chosen[: max(1, drawn // (4 * POINTS))]
            right_cells = np.zeros(0, dtype=bool)
            if len(keep):
                x = points_in(keep, space[0], POINTS, seed + 1)
                right_cells = right_on(folder, entry, x).reshape(len(keep), POINTS).any(axis=1)
            out["marked_right"], out["tested"] = int(right_cells.sum()), int(len(keep))
        elif wrong:
            out["marked_right"], out["tested"] = int(right_on(folder, entry, chosen).sum()) if len(chosen) else 0, int(len(chosen))
        elif real:  # a cell is right only if every point of it is: points drawn inside each marked cell
            keep = chosen[: max(1, drawn // (4 * POINTS))]
            wrong_cells = np.zeros(0, dtype=bool)
            if len(keep):
                x = points_in(keep, space[0], POINTS, seed + 1)
                wrong_cells = (~right_on(folder, entry, x)).reshape(len(keep), POINTS).any(axis=1)
            out["marked_wrong"], out["tested"] = int(wrong_cells.sum()), int(len(keep))
        else:
            out["marked_wrong"], out["tested"] = int((~right_on(folder, entry, chosen)).sum()) if len(chosen) else 0, int(len(chosen))
    against = out["marked_right"] if wrong else out["marked_wrong"]  # marked inputs that are not what the proof says
    out["describes"] = bool(out["count_agrees"] and against == 0)
    if not out["describes"]:
        said = []
        what = " wrong" if wrong else ""
        if not out["count_agrees"]:
            said.append((f"it marks {marked:,} inputs and the proof certifies {int(certified):,}{what}" if exact else
                         f"it marks {marked:,} of {len(marks):,} drawn, about {out['estimate']:,} in all, and the proof certifies "
                         f"{int(certified):,}{what}"))
        if against:
            said.append(f"{against:,} of the {out['tested']:,} marked ones tested are answered "
                        f"{'correctly' if wrong else 'wrongly'} by the network")
        out["why"] = "; ".join(said)
    return out


def _check_points(cfg: dict, folder, entry: dict, source: str, py_dir, out: dict, certified: int, total: int,
                  positions: int, seed: int, sandbox_dir, drawn: int, run_path, wrong: bool) -> dict:
    """The check of covered_points (wrong: covered_wrong_points): on real inputs drawn from the standard normal
    distribution, the marked share against the certified share, and the marked inputs against the network."""
    name = name_of(wrong)
    x = np.random.default_rng(seed).standard_normal((drawn, positions))
    marks, error = run(cfg, folder, entry, source, py_dir, x, sandbox_dir, run_path, wrong=wrong, function=points_of(wrong))
    if marks is None:
        return {**out, "status": "failed", "why": f"{name} did not run to the end: {error}"}
    marked = int(marks.sum())
    out.update(status="ok", why="", how="drawn", on="points", rows=int(len(marks)), marked=marked)
    p = int(certified) / total
    out["estimate"] = round(marked / len(marks) * total)
    out["count_agrees"] = abs(marked / len(marks) - p) <= SIGMAS * math.sqrt(max(p * (1 - p), 1 / len(marks)) / len(marks))
    keep = x[marks][: max(1, drawn // 4)]
    answered = right_on(folder, entry, keep) if len(keep) else np.zeros(0, dtype=bool)
    if wrong:
        out["marked_right"], out["tested"] = int(answered.sum()), int(len(keep))
    else:
        out["marked_wrong"], out["tested"] = int((~answered).sum()), int(len(keep))
    against = out["marked_right"] if wrong else out["marked_wrong"]
    out["describes"] = bool(out["count_agrees"] and against == 0)
    if not out["describes"]:
        said = []
        what = " wrong" if wrong else ""
        if not out["count_agrees"]:
            said.append(f"it marks {marked:,} of {len(marks):,} drawn real inputs, about {out['estimate']:,} cells' worth "
                        f"of the probability, and the proof certifies {int(certified):,}{what}")
        if against:
            said.append(f"{against:,} of the {out['tested']:,} marked ones tested are answered "
                        f"{'correctly' if wrong else 'wrongly'} by the network")
        out["why"] = "; ".join(said)
    return out


def line(verdict: dict | None, unit: str = "input") -> str:
    """One line of a verdict, for a log, a report or a prompt."""
    wrong = bool(verdict) and verdict.get("kind") == "wrong"
    fn = f"function of the wrong {unit}s" if wrong else "covered function"
    if not verdict:
        return "the covered function was not checked"
    if verdict["status"] != "ok":
        return f"no usable {fn}: {verdict['why']}"
    drawn = "real inputs" if verdict.get("on") == "points" else f"{unit}s"
    how = (f"run on every {unit}" if verdict["how"] == "every input" else f"run on {verdict['rows']:,} drawn {drawn}")
    if verdict["describes"]:
        return (f"the {fn} describes the proof ({how}): it marks {verdict['marked']:,}"
                + ("" if verdict["how"] == "every input" else
                   f" of them, about {verdict['estimate']:,} {unit}s' worth in all" if verdict.get("on") == "points" else
                   f" of them, about {verdict['estimate']:,} in all")
                + f", the proof certifies {verdict['certified']:,}{' wrong' if wrong else ''}, and none of the "
                f"{verdict['tested']:,} marked ones tested is answered {'correctly' if wrong else 'wrongly'}")
    return f"the {fn} does not describe the proof ({how}): {verdict['why']}"


def check_file(wrong: bool = False) -> str:
    return "covered_wrong_check.json" if wrong else "covered_check.json"


def read(submission: Path, wrong: bool = False) -> dict | None:
    f = Path(submission) / check_file(wrong)
    try:
        return json.loads(f.read_text()) if f.is_file() else None
    except ValueError:
        return None


def checked(cfg: dict, folder, entry: dict, submission: Path, certified: int, py_dir: Path | None = None,
            run_path: Path | None = None, wrong: bool = False) -> dict:
    """The verdict for a submission, made once and kept beside it (covered_check.json; wrong:
    covered_wrong_check.json)."""
    kept = read(submission, wrong)
    if kept is not None and kept.get("certified") == int(certified):
        return kept
    verdict = check(cfg, folder, entry, submission, certified, py_dir, run_path=run_path, wrong=wrong)
    (Path(submission) / check_file(wrong)).write_text(json.dumps(verdict, indent=1))
    return verdict
