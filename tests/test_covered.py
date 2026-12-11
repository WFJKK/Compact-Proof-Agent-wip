"""The covered function (core/open_lane/covered.py): which inputs a scored proof certifies, as the agent's code,
saved with the proof and checked afterwards against the proof's count and the network's answers.

What is tested here: the check on every input of a small network (a function that describes a proof, one whose
count is off, one that marks an input the network gets wrong, one that fails, none), the check on drawn cells of
a network on real inputs, that the function runs in the sandbox with weights and info and its py/ files, that
submit_candidate keeps the file with a scored proof of a free round and says so, and the prompt's line."""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest

from core import loop
from core.inputs import all_inputs
from core.model_folder import load_model_folder
from core.open_lane import covered
from core.open_lane.session import Session
from core.run_config import resolve
from core.zoo import correct_mask, network_entry
from tests.test_free_workflow import _cfg, _load, _session, _stand_ins  # noqa: F401 (the stand-in surface)
from tests.test_open_lane_compiled import COL, NA, SCORED, run_service
from tests.test_stages import A

RNN = "rnn2nd_real_tiny-k8-s0"


def _network(tmp_path: Path, model: str = "tests/max2_ladder", network: str | None = None):
    raw = _cfg(tmp_path, model if network is None else "tests/max2_ladder")
    if network is not None:  # another test model, on the same stand-ins and with the same worked example
        raw.update(model=model, networks=[network])
        raw["open_lane"]["example"] = "examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean"
    cfg = _load(tmp_path, raw)
    folder = load_model_folder(resolve(cfg["model"]))
    entry = loop.select_networks(folder, cfg)[0]
    return cfg, folder, entry


def _proof(tmp_path: Path, code: str | None) -> Path:
    sub = tmp_path / "submission"
    sub.mkdir(exist_ok=True)
    if code is None:
        (sub / covered.NAME).unlink(missing_ok=True)
    else:
        (sub / covered.NAME).write_text(code)
    return sub


def test_a_function_that_marks_the_proofs_inputs_describes_it(tmp_path):
    cfg, folder, entry = _network(tmp_path)
    space = folder.input_space(entry["setting"])
    x, right = all_inputs(space), correct_mask(folder, entry["id"])
    # a proof that certifies the right inputs whose two tokens differ, say
    want = right & (x[:, 0] != x[:, 1])
    table = "RIGHT = " + repr(right.astype(int).tolist()) + "\n"
    code = table + f"def covered(inputs):\n    i = inputs[:, 0] * {space[1]} + inputs[:, 1]\n    return np.array(RIGHT)[i].astype(bool) & (inputs[:, 0] != inputs[:, 1])\n"
    v = covered.check(cfg, folder, entry, _proof(tmp_path, code), int(want.sum()))
    assert v["status"] == "ok" and v["describes"] is True and v["how"] == "every input"
    assert (v["rows"], v["marked"], v["marked_wrong"], v["tested"]) == (len(x), int(want.sum()), 0, int(want.sum()))
    assert covered.line(v) == (f"the covered function describes the proof (run on every input): it marks {int(want.sum()):,}, the proof "
                               f"certifies {int(want.sum()):,}, and none of the {int(want.sum()):,} marked ones tested is answered wrongly")
    # the same function beside a proof with another count does not describe that proof
    off = covered.check(cfg, folder, entry, _proof(tmp_path, code), int(want.sum()) - 3)
    assert off["describes"] is False and off["count_agrees"] is False and off["marked_wrong"] == 0
    assert f"it marks {int(want.sum()):,} inputs and the proof certifies {int(want.sum()) - 3:,}" in covered.line(off)


def test_a_marked_input_the_network_gets_wrong_is_found(tmp_path):
    cfg, folder, entry = _network(tmp_path, "tests/rnn2nd_tiny", "rnn2nd_tiny-v4-s0")  # right on 24 of its 64 inputs
    space = folder.input_space(entry["setting"])
    right = correct_mask(folder, entry["id"])
    wrong = int((~right).sum())
    assert wrong == 40
    v = covered.check(cfg, folder, entry, _proof(tmp_path, "def covered(inputs):\n    return np.ones(len(inputs), dtype=bool)\n"), len(right))
    assert v["count_agrees"] is True and v["marked_wrong"] == wrong and v["describes"] is False
    assert f"{wrong:,} of the {len(right):,} marked ones tested are answered wrongly by the network" in covered.line(v)
    assert space  # the whole space was run


def test_the_function_of_a_proof_of_wrong_inputs_is_checked_the_same_way(tmp_path):
    """covered_wrong.py, saved with a proof of wrong inputs: as many marked as the proof certifies wrong, and every
    marked input one the network answers wrongly. With both functions the inputs no proof settles are code too."""
    cfg, folder, entry = _network(tmp_path, "tests/rnn2nd_tiny", "rnn2nd_tiny-v4-s0")  # right on 24 of its 64 inputs
    right = correct_mask(folder, entry["id"])
    table = "RIGHT = " + repr(right.astype(int).tolist()) + "\n"
    index = "inputs[:, 0] * 16 + inputs[:, 1] * 4 + inputs[:, 2]"
    code = table + f"def covered_wrong(inputs):\n    return ~np.array(RIGHT)[{index}].astype(bool) & (inputs[:, 0] > 0)\n"
    x = all_inputs(folder.input_space(entry["setting"]))
    want = int((~right & (x[:, 0] > 0)).sum())
    sub = tmp_path / "submission"
    sub.mkdir()
    (sub / covered.WRONG_NAME).write_text(code)
    v = covered.check(cfg, folder, entry, sub, want, wrong=True)
    assert v["status"] == "ok" and v["kind"] == "wrong" and v["describes"] is True and v["how"] == "every input"
    assert (v["marked"], v["marked_right"], v["tested"]) == (want, 0, want) and "marked_wrong" not in v
    assert covered.line(v) == (f"the function of the wrong inputs describes the proof (run on every input): it marks {want}, the "
                               f"proof certifies {want} wrong, and none of the {want} marked ones tested is answered correctly")
    # another count, or a marked input the network answers correctly: it does not describe the proof
    off = covered.check(cfg, folder, entry, sub, want - 2, wrong=True)
    assert off["describes"] is False and f"it marks {want} inputs and the proof certifies {want - 2} wrong" in covered.line(off)
    (sub / covered.WRONG_NAME).write_text("def covered_wrong(inputs):\n    return np.ones(len(inputs), dtype=bool)\n")
    v = covered.check(cfg, folder, entry, sub, len(right), wrong=True)
    assert v["describes"] is False and v["marked_right"] == 24
    assert "24 of the 64 marked ones tested are answered correctly by the network" in covered.line(v)
    # a file of the other name is not this proof's; the verdict is kept beside the proof under its own name
    (sub / covered.WRONG_NAME).unlink()
    (sub / covered.NAME).write_text("def covered(inputs):\n    return np.zeros(len(inputs), dtype=bool)\n")
    v = covered.checked(cfg, folder, entry, sub, 5, wrong=True)
    assert v["status"] == "missing" and covered.line(v) == "no usable function of the wrong inputs: no covered_wrong.py was saved with the proof"
    assert json.loads((sub / "covered_wrong_check.json").read_text()) == v and not (sub / "covered_check.json").exists()
    assert "covered_wrong(inputs)" in covered.prompt_line(False, [4, 4, 4], wrong=True) and covered.name_of(True) == "covered_wrong.py"


def test_cells_proved_wrong_are_tested_at_points_inside_them(tmp_path):
    """On a network that reads real numbers a proof of wrong inputs counts cells wrong at every point (the Lean
    service's policy v25): covered_wrong.py marks cells, and a marked cell is tested at points drawn inside it, where
    one point the network answers correctly settles that the cell is not wrong."""
    cfg, folder, entry = _network(tmp_path, "tests/rnn2nd_real_tiny", RNN)
    space = folder.input_space(entry["setting"])
    line = covered.prompt_line(True, space, wrong=True)
    assert "covered_wrong(inputs): rows of cells (one bin index per position, 0 to 7)" in line and "proves the cell wrong" in line
    sub = tmp_path / "submission"
    sub.mkdir()
    # every cell marked wrong: the network answers some points of them correctly
    (sub / covered.WRONG_NAME).write_text("def covered_wrong(cells):\n    return np.ones(len(cells), dtype=bool)\n")
    v = covered.check(cfg, folder, entry, sub, int(np.prod(space)), drawn=4000, wrong=True)
    assert v["status"] == "ok" and v["kind"] == "wrong" and v["how"] == "drawn" and v["count_agrees"] is True
    assert v["tested"] == 250 and 0 < v["marked_right"] <= 250 and v["describes"] is False
    assert "of the 250 marked ones tested are answered correctly by the network" in covered.line(v, "cell")
    # none marked, and none proved: it describes the proof
    (sub / covered.WRONG_NAME).write_text("def covered_wrong(cells):\n    return np.zeros(len(cells), dtype=bool)\n")
    v = covered.check(cfg, folder, entry, sub, 0, drawn=4000, wrong=True)
    assert v["describes"] is True and (v["tested"], v["marked_right"]) == (0, 0)
    assert covered.line(v, "cell").startswith("the function of the wrong cells describes the proof (run on 4,000 drawn cells)")


def test_a_function_that_fails_or_is_missing_is_said_so_and_decides_nothing(tmp_path):
    cfg, folder, entry = _network(tmp_path)
    for code, said in (("def covered(inputs):\n    return 1 / 0\n", "ZeroDivisionError"),
                       ("def covered(inputs):\n    return np.ones(3, dtype=bool)\n", "one value per row"),
                       ("x = 1\n", "defines no function covered"),
                       ("import os\ndef covered(inputs):\n    os._exit(0)\n", "")):
        v = covered.check(cfg, folder, entry, _proof(tmp_path, code), 5)
        assert v["status"] == "failed" and v["describes"] is False and said in v["why"], v
        assert covered.line(v).startswith("no usable covered function: covered.py did not run to the end")
    v = covered.check(cfg, folder, entry, _proof(tmp_path, None), 5)
    assert v["status"] == "missing" and covered.line(v) == "no usable covered function: no covered.py was saved with the proof"
    assert covered.line(None) == "the covered function was not checked"


def test_the_function_has_the_weights_the_sizes_and_its_own_python_files(tmp_path):
    cfg, folder, entry = _network(tmp_path)
    py = tmp_path / "py"
    py.mkdir()
    (py / "rule.py").write_text("def first_is(inputs, v):\n    return inputs[:, 0] == v\n")
    code = ("from rule import first_is\n"
            "assert sorted(weights) and info['input_space'] and isinstance(info['sizes'], dict)\n"
            "def covered(inputs):\n    return first_is(inputs, 0) & (inputs[:, 1] < 0)\n")
    v = covered.check(cfg, folder, entry, _proof(tmp_path, code), 0, py_dir=py)
    assert v["status"] == "ok" and v["marked"] == 0 and v["describes"] is True


def test_the_function_runs_as_it_ran_in_its_session(tmp_path):
    """The check runs the saved text where it stood in its session, as a file of py/: a table it reads from beside
    itself is found, and a py/ file it imports has weights, info and np as under run_python. The run of 9 December
    2026 (linear-max4-free-smoke-opus-2, round 2): covered_wrong.py read py/full_split.json through __file__, the
    check ran it from another folder, and a function that was right counted as unusable."""
    cfg, folder, entry = _network(tmp_path, "tests/rnn2nd_tiny", "rnn2nd_tiny-v4-s0")  # right on 24 of its 64 inputs
    right = correct_mask(folder, entry["id"])
    wrong_rows = [[int(v) for v in row] for row in all_inputs(folder.input_space(entry["setting"]))[~right]]
    py = tmp_path / "py"
    py.mkdir()
    (py / "full_split.json").write_text(json.dumps({"wrong": wrong_rows}))
    # a helper of py/ that uses np and weights as a session's files may, without importing or being handed them
    (py / "rows.py").write_text("def as_set(rows):\n    assert sorted(weights) and info['input_space']\n"
                                "    return set(tuple(int(t) for t in r) for r in np.asarray(rows))\n")
    code = ("import json, os\nfrom rows import as_set\n_here = os.path.dirname(os.path.abspath(__file__))\n"
            "def covered_wrong(inputs):\n"
            "    listed = as_set(json.load(open(os.path.join(_here, 'full_split.json')))['wrong'])\n"
            "    return np.array([tuple(int(t) for t in row) in listed for row in inputs], dtype=bool)\n")
    sub = tmp_path / "submission"
    sub.mkdir()
    (sub / covered.WRONG_NAME).write_text(code)
    v = covered.check(cfg, folder, entry, sub, len(wrong_rows), py_dir=py, wrong=True)
    assert v["status"] == "ok" and v["describes"] is True and (v["marked"], v["marked_right"]) == (40, 0), v
    # the text that runs is the one saved with the proof, whatever py/ holds under that name by now
    (py / covered.WRONG_NAME).write_text("def covered_wrong(inputs):\n    return 1 / 0\n")
    assert covered.check(cfg, folder, entry, sub, len(wrong_rows), py_dir=py, wrong=True)["describes"] is True
    # without the table the failure is the function's own, and it names the saved text's line
    (py / "full_split.json").unlink()
    v = covered.check(cfg, folder, entry, sub, len(wrong_rows), py_dir=py, wrong=True)
    assert v["status"] == "failed" and "full_split.json" in v["why"] and "given/covered_wrong.py" in v["why"], v
    # the same for the function of a proof of correct inputs, and with no py/ folder at all
    code = ("import os\n_here = os.path.dirname(os.path.abspath(__file__))\n"
            "def covered(inputs):\n    return np.zeros(len(inputs), dtype=bool) | os.path.isfile(os.path.join(_here, 'none.json'))\n")
    (sub / covered.NAME).write_text(code)
    assert covered.check(cfg, folder, entry, sub, 0, py_dir=py)["describes"] is True
    assert covered.check(cfg, folder, entry, sub, 0)["describes"] is True


def test_a_large_space_is_checked_on_drawn_inputs(tmp_path):
    cfg, folder, entry = _network(tmp_path)
    space = folder.input_space(entry["setting"])
    x, right = all_inputs(space), correct_mask(folder, entry["id"])
    want = right & (x[:, 0] > x[:, 1])
    table = "RIGHT = " + repr(right.astype(int).tolist()) + "\n"
    code = table + f"def covered(inputs):\n    i = inputs[:, 0] * {space[1]} + inputs[:, 1]\n    return np.array(RIGHT)[i].astype(bool) & (inputs[:, 0] > inputs[:, 1])\n"
    v = covered.check(cfg, folder, entry, _proof(tmp_path, code), int(want.sum()), full=100, drawn=20_000)
    assert v["how"] == "drawn" and v["rows"] == 20_000 and v["describes"] is True and v["marked_wrong"] == 0
    assert abs(v["estimate"] - int(want.sum())) < 0.1 * len(x)
    far = covered.check(cfg, folder, entry, _proof(tmp_path, code), int(want.sum()) // 4, full=100, drawn=20_000)
    assert far["count_agrees"] is False and "drawn" in covered.line(far)
    again = covered.check(cfg, folder, entry, _proof(tmp_path, code), int(want.sum()), full=100, drawn=20_000)
    assert again == v  # the same seed draws the same inputs


def test_cells_of_a_network_on_real_inputs_are_tested_at_points_inside_them(tmp_path):
    cfg, folder, entry = _network(tmp_path, "tests/rnn2nd_real_tiny")
    space = folder.input_space(entry["setting"])
    bins = space[0]
    assert folder.task.ENCODING == "real" and "one bin index per position, 0 to 7" in covered.prompt_line(True, space)
    cells = covered.drawn_rows(space, 50, 3)
    pts = covered.points_in(cells, bins, 4, 1)
    assert pts.shape == (200, len(space))
    from statistics import NormalDist

    below = np.vectorize(NormalDist().cdf)(pts) * bins  # every point lies in its cell's bins
    assert (np.floor(below) == np.repeat(cells, 4, axis=0)).all()
    # every cell marked: the count agrees with the whole space, and the cells the network gets wrong inside show
    everything = covered.check(cfg, folder, entry, _proof(tmp_path, "def covered(cells):\n    return np.ones(len(cells), dtype=bool)\n"),
                               int(np.prod(space)), drawn=4000)
    assert everything["how"] == "drawn" and everything["count_agrees"] is True and everything["tested"] == 250
    nothing = covered.check(cfg, folder, entry, _proof(tmp_path, "def covered(cells):\n    return np.zeros(len(cells), dtype=bool)\n"), 0, drawn=4000)
    assert nothing["describes"] is True and nothing["tested"] == 0


def test_a_proof_that_bounds_a_probability_describes_itself_by_points(tmp_path):
    """On real inputs a proof may bound the probability of a set of real inputs that is not made of whole cells (the
    owner's, 11 December 2026). It describes itself by covered_points(x), real inputs in; the check runs that in place
    of the function on cells, on real inputs drawn from the standard normal distribution, compares the marked share
    with the certified share and tests the marked inputs against the network. The same for a proof of wrong inputs
    (covered_wrong_points)."""
    cfg, folder, entry = _network(tmp_path, "tests/rnn2nd_real_tiny", RNN)
    space = folder.input_space(entry["setting"])
    T = int(np.prod(space))
    assert "covered_points(x)" in covered.prompt_line(True, space) and "covered_points" not in covered.prompt_line(False, [8, 8])
    assert "covered_wrong_points(x)" in covered.prompt_line(True, space, wrong=True)
    sub = tmp_path / "submission"
    sub.mkdir()
    # half of the inputs, by the sign of the first number, and half of all cells certified: the shares agree
    (sub / covered.NAME).write_text("def covered(cells):\n    raise RuntimeError('not used')\n\n"
                                    "def covered_points(x):\n    return x[:, 0] > 0\n")
    v = covered.check(cfg, folder, entry, sub, T // 2, drawn=4000)
    assert (v["status"], v["on"], v["how"], v["count_agrees"], v["tested"]) == ("ok", "points", "drawn", True, 1000)
    # none marked and nothing certified: it describes the proof; none marked and half certified: it does not
    (sub / covered.NAME).write_text("def covered_points(x):\n    return np.zeros(len(x), dtype=bool)\n")
    v = covered.check(cfg, folder, entry, sub, 0, drawn=4000)
    assert v["describes"] is True and (v["tested"], v["marked_wrong"]) == (0, 0)
    assert covered.line(v, "cell").startswith("the covered function describes the proof (run on 4,000 drawn real inputs)")
    v = covered.check(cfg, folder, entry, sub, T // 2, drawn=4000)
    assert v["count_agrees"] is False and v["describes"] is False and "of 4,000 drawn real inputs" in v["why"]
    # every input marked wrong: the network answers some of them correctly
    (sub / covered.WRONG_NAME).write_text("def covered_wrong_points(x):\n    return np.ones(len(x), dtype=bool)\n")
    v = covered.check(cfg, folder, entry, sub, T, drawn=4000, wrong=True)
    assert (v["on"], v["kind"], v["count_agrees"], v["tested"]) == ("points", "wrong", True, 1000)
    assert 0 < v["marked_right"] <= 1000 and v["describes"] is False


def test_the_prompt_of_a_free_run_asks_for_the_function(tmp_path):
    from core.open_lane import free_prompt

    cfg, folder, entry = _network(tmp_path)
    part1 = free_prompt.shown_texts(cfg, folder, [entry])["the free prompt's first part"]
    assert "- py/covered.py: keep it in line with your best scored proof. It defines covered(inputs): rows of inputs" in part1
    assert "Afterwards it is run on every input" in part1 and "it is not part of the score." in part1
    assert "inputs drawn at random" in covered.prompt_line(False, [64] * 5)


def test_a_scored_proof_of_a_free_round_keeps_the_function_as_it_stands(tmp_path, monkeypatch):
    monkeypatch.setattr(Session, "_service", run_service())
    s, cfg, entries = _session(tmp_path)
    s.start_clock(600.0, 0.0)
    mine = COL.replace(NA, "N_model")
    s.call("lean_check", {"path": "Candidate/Col.lean", "source": mine, "network": "model", "checker": "Candidate.Col.D"})
    r = s.call("submit_candidate", {"network": "model", "modules": ["Candidate/Col.lean"], "scored": SCORED})
    assert r["status"] == "accepted" and r["covered"].startswith("Nothing was saved with this proof to say which inputs it certifies (no py/covered.py)")
    first = sorted((s.path / "submissions").iterdir())[-1]
    assert not (first / covered.NAME).exists()
    code = "def covered(inputs):\n    return inputs[:, 0] >= 0\n"
    out = s.call("run_python", {"network": "model", "code": code, "save_as": "py/covered.py"})
    assert out["status"] == "ok"
    r = s.call("submit_candidate", {"network": "model", "modules": ["Candidate/Col.lean"], "scored": SCORED})
    assert r["covered"] == "py/covered.py was saved with this proof, as it stands now."
    second = sorted((s.path / "submissions").iterdir())[-1]
    assert second != first and (second / covered.NAME).read_text() == code
    # run_python finds in an imported file of py/ what the pipeline's own run of it defines there: weights, info, np
    seen = s.call("run_python", {"network": "model", "code": (
        "import covered\nprint(int(covered.covered(np.zeros((3, len(info['input_space'])), dtype=int)).sum()))")})
    assert seen["status"] == "ok" and seen["output"].strip() == "3", seen
    # an auxiliary lemma certifies nothing: no function goes with it
    aux = s.call("submit_candidate", {"network": "model", "modules": ["Candidate/Col.lean"], "kind": "auxiliary", "theorem": "Candidate.Col.D_sound"})
    assert "covered" not in aux
    # the verdict, made once and kept beside the proof
    folder = load_model_folder(resolve(cfg["model"]))
    v = covered.checked(cfg, folder, entries[0], second, r["certified_count"], s.path / "py")
    assert v["status"] == "ok" and json.loads((second / "covered_check.json").read_text()) == v == covered.checked(cfg, folder, entries[0], second, r["certified_count"])
    assert network_entry(folder, A)["id"] == A
