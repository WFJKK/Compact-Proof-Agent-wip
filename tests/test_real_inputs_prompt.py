"""A run on a network that reads real numbers (open_lane.inputs real): its templates are the compiled run's with the
passages about inputs, brute force and the specification rewritten (core.open_lane.real_inputs), it shows the agent
the minimal surface for such networks, and its prompt states the claim on cells."""

from __future__ import annotations

import os
import re
from pathlib import Path

import pytest

from core.agent.build_prompt import fill, forbidden, load_template, placeholders
from core.model_folder import load_model_folder
from core.open_lane import prompt, real_inputs, surface, workflow
from core.run_config import RunConfigError, load_run_config
from core.util import REPO_ROOT

PROMPTS = REPO_ROOT / "core" / "agent" / "prompts"
REAL_RUN = REPO_ROOT / "config" / "pilot" / "rnn-2nd-argmax10-real-ptl-1.yaml"
GRID_RUN = REPO_ROOT / "config" / "pilot" / "rnn-2nd-argmax10-ptl-1.yaml"


def headings(text: str) -> list[str]:
    return [ln for ln in text.splitlines() if re.fullmatch(r"[A-Z][A-Z0-9 ,:'()-]+", ln.strip() or "-")]


@pytest.mark.parametrize("token, real", sorted(real_inputs.TEMPLATES.items()))
def test_the_real_templates_are_the_compiled_ones_rewritten(token, real):
    old, new = (PROMPTS / f"{token}.md").read_text(), (PROMPTS / f"{real}.md").read_text()
    assert real_inputs.rewrite(old) == new
    (o1, o2), (n1, n2) = load_template(token), load_template(real)
    assert n2 == o2 and placeholders(n1) == placeholders(o1) and headings(n1) == headings(o1)
    flat = " ".join(n1.split())
    assert "QuantileBounds task.bins w → CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task" in flat
    assert "n ≤ numCorrect graph w task" not in flat.replace("as a checker on tokens proves `n ≤ numCorrect graph w task`", "")
    assert "brute force" not in flat.lower() and "brute-force" not in flat.lower()
    assert "—" not in new


def test_every_passage_is_rewritten_somewhere_and_nowhere_twice():
    texts = [(PROMPTS / f"{t}.md").read_text() for t in real_inputs.TEMPLATES]
    for old, _ in real_inputs.PASSAGES:
        assert any(old in t for t in texts), old[:60]
        assert all(t.count(old) <= 1 for t in texts), old[:60]


def test_a_real_run_takes_the_real_templates_and_a_token_run_its_own():
    real, grid = load_run_config(REAL_RUN), load_run_config(GRID_RUN)
    assert real["open_lane"]["inputs"] == "real" and grid["open_lane"]["inputs"] == "tokens"
    assert workflow.templates(real) == workflow.TEMPLATES_REAL and workflow.general_template(real) == workflow.GENERAL_REAL
    assert workflow.templates(grid) == workflow.TEMPLATES_COMPILED and workflow.general_template(grid) == workflow.GENERAL_COMPILED
    assert surface.surface_name(real["open_lane"]) == "minimal-real" and surface.surface_name(grid["open_lane"]) == "minimal"


def test_the_inputs_are_the_model_folders_to_say(tmp_path):
    text = REAL_RUN.read_text().replace("extends: rnn-2nd-argmax10-real.yaml", f"extends: {REAL_RUN.parent / 'rnn-2nd-argmax10-real.yaml'}")
    p = tmp_path / "run.yaml"
    p.write_text(text + "\n" if "inputs:" in text else text.replace("open_lane:\n", "open_lane:\n  inputs: tokens\n", 1))
    with pytest.raises(RunConfigError, match="model folder's to say"):
        load_run_config(p)
    q = tmp_path / "kernel.yaml"
    q.write_text(REAL_RUN.read_text().replace("extends: rnn-2nd-argmax10-real.yaml", f"extends: {REAL_RUN.parent / 'rnn-2nd-argmax10-real.yaml'}")
                 .replace("  instance: compiled\n", "  instance: kernel\n", 1))
    with pytest.raises(RunConfigError, match="instance compiled"):
        load_run_config(q)


def lean_project_or_skip(cfg: dict) -> Path:
    project = Path(cfg["open_lane"]["lean_project"]).expanduser()
    if not (project / "CompactCheck" / "SpecReal.lean").is_file():
        pytest.skip("the Lean project at open_lane.lean_project has no networks on real inputs (policy v20)")
    return project


def test_a_real_runs_first_part_states_the_claim_on_cells_and_shows_only_its_surface():
    cfg = load_run_config(REAL_RUN)
    project = lean_project_or_skip(cfg)
    folder = load_model_folder(REPO_ROOT / cfg["model"])
    from core.zoo import networks

    entries = [n for n in networks(folder, split=None) if n["id"] in cfg["networks"]]
    for phase_template in workflow.TEMPLATES_REAL.values():
        part1 = fill(load_template(phase_template)[0], prompt.static_values(cfg, folder, entries))
        flat = " ".join(part1.split())
        assert "def task : RTask" in part1 and "def CellsBound" in part1 and "def CorrectAt" in part1
        assert "95.310%" in flat and "1,267,650,600,228,229,401,496,703,205,376 cells" in flat
        assert "the rule for one cell" in flat and "rcell : Graph → RTask → List Nat → M B" in part1
        assert "cell on every cell" in flat and "B divided by the number of cells" in flat
        s = surface.of_run(cfg)
        surface.check(s, project, {"part1": part1}, forbidden(folder))  # raises if anything shown is not allowed
    assert "CompactCheck/SpecReal.lean" in s["files"] and "CompactCheck/GeneralReal.lean" not in s["files"]
    assert s["files"]["CompactCheck/CountedOps.lean"].endswith(os.path.join("minimal-real", "CompactCheck", "CountedOps.lean"))


def test_the_scoreboard_of_a_real_run_counts_cells():
    entries = [{"id": "net", "setting": "k1024", "n_inputs": 1024 ** 10, "real_correct": 10 ** 29, "E": 2478,
                "B": 2478 + 1024 ** 10 * 5865, "real_accuracy": 0.95}]
    text = prompt.finishing_scoreboard([], entries, 4.0, real=True)
    assert "the rule for one cell" in text and "brute force" not in text
    assert prompt.finishing_scoreboard([], entries, 4.0) == prompt.finishing_scoreboard([], entries, 4.0, real=False)


def test_the_real_surface_fits_the_library_the_lean_project_built(monkeypatch):
    """The probes of the minimal surface for networks on real inputs, asked of the library the Lean project built,
    as a run's preflight asks them (offered.self_check): the specification on real inputs, the table's test,
    counting cells and the rule for one cell come out shown; the measure theory behind the count (Normal.lean) and
    the rule's soundness over a cell's box (GeneralReal.lean) closed; what the shown definitions mention of those
    two files comes out exposed."""
    from core.open_lane import inspect, offered
    from tests.test_surface import BUILT, LEAN, PROJECT

    if LEAN is None or PROJECT is None or not {"CompactCheck.SpecReal", "CompactCheck.CellRule", "CompactCheck.SemanticsKernel"} <= set(BUILT):
        pytest.skip("needs the library the Lean project built, with networks on real inputs (policy v20)")
    monkeypatch.setattr(inspect, "lean_binary", lambda project: LEAN)
    cfg = load_run_config(REAL_RUN)
    cfg["open_lane"]["lean_project"] = str(PROJECT)
    s = surface.of_run(cfg)
    assert len(s["probes"]["closed"]) > len(surface.definition("minimal")["probes"]["closed"])
    lib = offered.self_check(s, PROJECT)  # raises unless every probe comes out as the surface says
    mentioned = ["CompactCheck.Normal.TableBounds", "CompactCheck.Normal.stdNormalVec", "CompactCheck.realBox", "CompactCheck.boxDT"]
    got = offered.classify(s, PROJECT, mentioned)
    assert [got["classes"][n] for n in mentioned] == ["exposed"] * 4
    assert len(lib["exposed"]) < 80, lib["exposed"]
