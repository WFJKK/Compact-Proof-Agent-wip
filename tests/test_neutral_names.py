"""Neutral names (core/open_lane/neutral.py; docs/decisions/agent-told-nothing.md, "Neutral names"): a run with
open_lane.neutral_names shows the agent its network as `model` and the worked example as example_run/ExampleRun,
while the repository and the run's records keep the real names.

What is tested here: the table of names, that a short name is never replaced inside a word, the check for names
left in a text, the setting (a free run must have it), a session's tools at the boundary on a stand-in for the
service (what the service is told, what the agent is answered), a run without the setting, and the check a run
makes before it starts, on the real Lean project where there is one."""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest
import yaml

from core import loop
from core.model_folder import load_model_folder
from core.open_lane import neutral, workflow
from core.open_lane.session import FREE_TOOLS, Session, ToolError
from core.run_config import RunConfigError, load_run_config, resolve
from core.util import REPO_ROOT
from tests.test_free_workflow import FREE_RUNS, _cfg, _load, _session, _stand_ins  # noqa: F401 (the stand-in surface)
from tests.test_open_lane_compiled import COL, NA, SCORED, run_service
from tests.test_stages import A

EXAMPLE = "examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean"
LEAN = Path(os.environ.get("COMPACT_PROOF_LEAN") or REPO_ROOT.parent / "Compact-Proof-Checker")
needs_lean = pytest.mark.skipif(not (LEAN / "examples" / "open_lane" / "max2_tiny_run").is_dir(), reason="no Lean project here")


def _table(run_id: str = "linear-max4-free-1", example: str | None = EXAMPLE, project: Path | None = None) -> dict:
    cfg = {"run_id": run_id, "model": "models/max4", "networks": ["max4-v64-s0"],
           "open_lane": {"neutral_names": True, "example": example}}
    return neutral.table(cfg, ["max4-v64-s0"], project)


# the names -------------------------------------------------------------------------------------------------
def test_a_runs_network_is_model_and_its_worked_example_example_run():
    t = _table()
    assert t["aliases"] == {"max4-v64-s0": "model"}
    assert neutral.alias_of("max4-v64-s0", t) == "model" and neutral.hidden_network("model", t) == "max4-v64-s0"
    assert neutral.hidden_network("something", t) == "something" and neutral.alias_of("other", t) is None
    said = ("Network: max4-v64-s0. Lean import: `import Protected.N_max4_v64_s0`, and the claim's "
            "Protected.N_max4_v64_s0_c4095_h0123456789abcdef; see examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean "
            "(namespace Candidate.Max2TinyRun, beside max2_tiny_scored) and models/max4/model.py")
    assert neutral.shown(said, t) == (
        "Network: model. Lean import: `import Protected.N_model`, and the claim's "
        "Protected.N_model_c4095_h0123456789abcdef; see examples/open_lane/example_run/Candidate/ExampleRun.lean "
        "(namespace Candidate.ExampleRun, beside example_scored) and models/model/model.py")
    assert neutral.leaks(neutral.shown(said, t), t, REPO_ROOT) == []
    # the path the agent names is the Lean project's file, and no other path is touched
    assert t["paths"] == {"examples/open_lane/example_run/Candidate/ExampleRun.lean": EXAMPLE}
    assert neutral.hidden_path("examples/open_lane/example_run/Candidate/ExampleRun.lean", t) == EXAMPLE
    assert neutral.hidden_path("Candidate/ExampleRun.lean", t) == "Candidate/ExampleRun.lean"
    assert neutral.hidden_path("examples/open_lane/example_scored/manifest.json", t) == "examples/open_lane/max2_tiny_scored/manifest.json"
    # every string of a tool's answer, keys included; numbers and the rest as they are
    assert neutral.shown_deep({"network": "max4-v64-s0", "n": 3, "steps": [{"module": "Protected.N_max4_v64_s0_c0"}, None]}, t) == \
        {"network": "model", "n": 3, "steps": [{"module": "Protected.N_model_c0"}, None]}


def test_a_second_network_of_the_run_has_a_name_of_its_own():
    cfg = {"run_id": "r", "model": "models/max4", "networks": ["max4-v64-s0", "max4-v64-s1"], "open_lane": {"neutral_names": True}}
    # a session on the second network: that one is `model`, and a text that still names the first says model-2
    t = neutral.table(cfg, ["max4-v64-s1"])
    assert t["aliases"] == {"max4-v64-s1": "model", "max4-v64-s0": "model-2"}
    assert neutral.shown("from N_max4_v64_s0_c7 to N_max4_v64_s1_c9", t) == "from N_model_2_c7 to N_model_c9"


def test_a_run_without_the_setting_has_no_table_and_nothing_is_renamed():
    cfg = {"run_id": "r", "model": "models/max4", "networks": ["max4-v64-s0"], "open_lane": {"example": EXAMPLE}}
    assert neutral.table(cfg, ["max4-v64-s0"]) == {} and neutral.of_run(cfg, ["max4-v64-s0"]) == {}
    assert neutral.shown("max4-v64-s0", {}) == "max4-v64-s0" and neutral.shown_deep({"a": "max4-v64-s0"}, {}) == {"a": "max4-v64-s0"}
    assert neutral.hidden_network("model", {}) == "model" and neutral.hidden_path("examples/x", {}) == "examples/x"


def test_a_short_name_is_never_replaced_inside_a_word():
    """A run's id is the person's to choose (`x` in a test): it is hidden where it is a folder of a path, and
    nowhere else. A short network id is replaced only where no letter or digit stands beside it."""
    t = _table(run_id="x", example=None)
    assert neutral.shown("the text of /runs/x/round_001 for each input x", t) == "the text of /runs/run/round_001 for each input x"
    assert neutral.shown({"text": "x"}, t) == {"text": "x"} and neutral.shown_deep({"text": "max"}, t) == {"text": "max"}
    cfg = {"run_id": "r", "model": "m", "networks": ["n1"], "open_lane": {"neutral_names": True}}
    short = neutral.table(cfg, ["n1"])
    assert neutral.shown("n1 and N_n1_c3, but not an1b or n12", short) == "model and N_model_c3, but not an1b or n12"
    assert neutral.leaks("an1b", short) == [] and neutral.leaks("N_n1", short) == ["n1"]


def test_a_name_left_in_a_text_is_found():
    t = _table()
    assert neutral.leaks("Network: max4-v64-s0", t, REPO_ROOT) == ["max4", "max4-v64-s0"]
    assert neutral.leaks("import Protected.N_max4_v64_s0", t, REPO_ROOT) == ["max4", "max4_v64_s0"]
    # a model folder's name, of this run or another, alone or in an identifier or a path
    for text, found in (("as in attn-max4", ["attn-max4", "max4"]), ("models/min4/model.py", ["min4"]), ("Candidate.Max4Run", ["max4"]),
                        ("rnn_2nd_argmax3_real_k1024_s0", ["rnn-2nd-argmax3", "rnn-2nd-argmax3-real"])):
        assert neutral.leaks(text, t, REPO_ROOT) == found, text
    # words that only hold such a name are not it
    for text in ("label x := x.foldl max 0", "the argmax of the logits", "administer", "Protected.N_model", "maximum 4"):
        assert neutral.leaks(text, t, REPO_ROOT) == [], text


# the setting -----------------------------------------------------------------------------------------------
def test_a_free_run_must_give_the_agent_neutral_names(tmp_path):
    cfg = _cfg(tmp_path)
    assert _load(tmp_path, cfg)["open_lane"]["neutral_names"] is True
    with pytest.raises(RunConfigError, match="free needs open_lane.neutral_names: true"):
        _load(tmp_path, {**cfg, "open_lane": {**cfg["open_lane"], "neutral_names": False}})
    with pytest.raises(RunConfigError, match="neutral_names must be true or false"):
        _load(tmp_path, {**cfg, "open_lane": {**cfg["open_lane"], "neutral_names": "yes"}})
    for name in FREE_RUNS:  # the prepared free runs have it
        assert load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml")["open_lane"]["neutral_names"] is True
    assert yaml.safe_load((REPO_ROOT / "config" / "defaults.yaml").read_text())["open_lane"]["neutral_names"] is False


# a session's tools -----------------------------------------------------------------------------------------
def _recording(monkeypatch) -> list:
    """The stand-in service, keeping what each call was told."""
    seen, inner = [], run_service()

    def service(self, args, timeout_s):
        seen.append(list(args))
        if args[0] != "compile":
            seen[-1] = [args[0], json.loads((Path(args[1]) / "manifest.json").read_text())]
        return inner(self, args, timeout_s)

    monkeypatch.setattr(Session, "_service", service)
    return seen


def test_the_agent_names_its_network_model_and_the_service_is_told_both_names(tmp_path, monkeypatch):
    seen = _recording(monkeypatch)
    s, cfg, entries = _session(tmp_path)
    s.start_clock(600.0, 0.0)
    names = s.state["neutral"]
    assert names["aliases"] == {A: "model"} and s.tools is FREE_TOOLS  # the tools' descriptions name no network
    mine = COL.replace(NA, "N_model")  # what an agent of this run writes: the module it was told to import
    out = s.call("lean_check", {"path": "Candidate/Col.lean", "source": mine, "network": "model", "checker": "Candidate.Col.D"})
    assert out["ok"] and seen[-1][seen[-1].index("--network"):][:4] == ["--network", A, "--as", "model"]
    assert (s.workspace / "Candidate" / "Col.lean").read_text() == mine  # the agent's own file, as it wrote it
    r = s.call("submit_candidate", {"network": "model", "modules": ["Candidate/Col.lean"], "scored": SCORED})
    assert r["status"] == "accepted"
    kind, manifest = seen[-1]
    assert kind == "submit" and manifest["network"] == A and manifest["network_as"] == "model"
    # nothing a tool answers names the network: the stand-in's answers hold its id, the agent's do not
    for answer in (out, r, s.call("read_file", {"path": "guide/checker.md", "lines": 400})):
        text = json.dumps(answer)
        assert A not in text and NA not in text and "max2_ladder" not in text, text[:300]
    assert out["protected_module"] == "Protected.N_model"  # the stand-in said Protected.N_<the network's id>
    # a refusal too, and the name the agent has is the one it is told to use
    with pytest.raises(ToolError) as refused:
        s.call("run_python", {"network": "another", "code": "print(1)"})
    assert "'another' is not one of this run's networks: ['model']" in str(refused.value) and A not in str(refused.value)
    # the run's own record of the submission is of the real network
    sub = sorted((s.path / "submissions").iterdir())[-1]
    assert json.loads((sub / "manifest.json").read_text())["network"] == A
    assert json.loads((sub / "receipt.json").read_text())["network"] == A


def test_the_worked_example_is_read_by_its_neutral_path(tmp_path, monkeypatch):
    _recording(monkeypatch)
    s, cfg, entries = _session(tmp_path)
    s.start_clock(600.0, 0.0)
    project = Path(s.state["lean_project"])
    (project / EXAMPLE).write_text("import Protected.N_max2_tiny_v8_s0\nnamespace Candidate.Max2TinyRun\n-- of max2_tiny_scored\n")
    s2 = s
    s2.state["neutral"] = neutral.of_run(cfg, [e["id"] for e in entries])  # as a session made with this example has it
    shown = "examples/open_lane/example_run/Candidate/ExampleRun.lean"
    assert s2.state["neutral"]["paths"] == {shown: EXAMPLE}
    out = s2.call("read_file", {"path": shown})
    assert out["path"] == shown
    assert out["text"] == "1: import Protected.N_example\n2: namespace Candidate.ExampleRun\n3: -- of example_scored"
    with pytest.raises(ToolError) as refused:  # what the refusal lists is the neutral path
        s2.call("read_file", {"path": "examples/open_lane/elsewhere.lean"})
    assert "examples/open_lane/example_run/" in str(refused.value) and "max2_tiny" not in str(refused.value)
    # a file beside the example's, where the run's surface serves the folder: by the folder's neutral name
    (project / "examples/open_lane/max2_tiny_run/manifest.json").write_text('{"network": "max2_tiny-v8-s0"}')
    assert neutral.hidden_path("examples/open_lane/example_run/manifest.json", s2.state["neutral"]) == \
        "examples/open_lane/max2_tiny_run/manifest.json"


def test_a_module_given_to_start_from_is_put_in_the_agents_names(tmp_path, monkeypatch):
    _recording(monkeypatch)
    draft = tmp_path / "Start.lean"
    draft.write_text(COL.replace("Candidate.Col", "Candidate.Start"))
    s, cfg, entries = _session(tmp_path, start_drafts=[{"path": "Candidate/Start.lean", "with": str(draft), "note": "to start from"}])
    text = (s.workspace / "Candidate" / "Start.lean").read_text()
    assert f"import Protected.N_model\n" in text and NA not in text and "open CompactCheck Protected.N_model" in text


def test_a_run_without_neutral_names_is_as_before(tmp_path, monkeypatch):
    seen = _recording(monkeypatch)
    s, cfg, entries = _session(tmp_path, k=2, workflow_mode="python_then_lean", discovery_rounds=1, neutral_names=False)
    s.start_clock(600.0, 0.0)
    assert "neutral" not in s.state
    out = s.call("lean_check", {"path": "Candidate/Col.lean", "source": COL, "network": A, "checker": "Candidate.Col.D"})
    assert out["ok"] and "--as" not in seen[-1] and out["protected_module"] == f"Protected.{NA}"
    r = s.call("submit_candidate", {"network": A, "modules": ["Candidate/Col.lean"], "scored": SCORED})
    assert r["status"] == "accepted" and "network_as" not in seen[-1][1]
    with pytest.raises(ToolError, match="'model' is not one of this run's networks"):
        s.call("lean_check", {"path": "Candidate/Col.lean", "source": COL, "network": "model"})


# the check before a run ------------------------------------------------------------------------------------
@pytest.mark.real_surface
@needs_lean
@pytest.mark.parametrize("name", FREE_RUNS)
def test_nothing_a_prepared_free_run_shows_the_agent_names_its_network(name):
    """On the real Lean project: the prompt as it is sent, the rules file, the tools' descriptions and the worked
    example hold no network's id and no model folder's name; without the renaming they hold several."""
    cfg = load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml", overrides={"open_lane.lean_project": str(LEAN)})
    folder = load_model_folder(resolve(cfg["model"]))
    entries = loop.select_networks(folder, cfg)
    assert loop.check_surface(cfg, folder, entries, lambda *a: None)
    t = neutral.of_run(cfg, [e["id"] for e in entries])
    assert list(t["aliases"].values()) == ["model"]
    from core.open_lane import free_prompt

    texts = free_prompt.shown_texts(cfg, folder, entries)
    texts["the worked example"] = (LEAN / cfg["open_lane"]["example"]).read_text()
    before = {what: neutral.leaks(text, t, REPO_ROOT) for what, text in texts.items()}
    assert before["the free prompt's first part"] and before["the worked example"], before
    for what, text in texts.items():
        assert neutral.leaks(neutral.shown(text, t), t, REPO_ROOT) == [], what
    part1 = neutral.shown(texts["the free prompt's first part"], t)
    assert "Network: model. Sizes: " in part1 and "`import Protected.N_model`" in part1 and 'network="model"' in part1


@pytest.mark.real_surface
@needs_lean
def test_a_run_whose_texts_would_still_name_a_model_does_not_start(tmp_path):
    cfg = load_run_config(REPO_ROOT / "config" / "pilot" / "linear-max4-free-1.yaml", overrides={"open_lane.lean_project": str(LEAN)})
    folder = load_model_folder(resolve(cfg["model"]))
    entries = loop.select_networks(folder, cfg)
    draft = tmp_path / "Start.lean"
    draft.write_text("-- nothing\n")
    cfg["open_lane"]["start_drafts"] = [{"path": "Candidate/Start.lean", "with": str(draft),
                                         "note": "the column proof of attn-max4, adapted"}]
    with pytest.raises(loop.LoopError, match="still names a network or a model folder: .*the note on the start draft.*attn-max4"):
        loop.check_surface(cfg, folder, entries, lambda *a: None)
    assert workflow.is_free(cfg)
