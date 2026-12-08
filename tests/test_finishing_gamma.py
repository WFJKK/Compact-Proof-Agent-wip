"""gamma, the weight of what a proof leaves uncertified in the cost of finishing (finishing_gamma;
docs/decisions/finishing-gamma.md):

    F = length + gamma * c * (correct inputs the proof does not certify),   score = B / best F.

1 is the score as it always was. Below 1 a short proof that certifies less gains on a long one that certifies
more. Tested here: the setting and what it needs, that every place the score is computed uses it, the numbers
of the attention network on four tokens (where the paper's sub-cubic proof overtakes the cubic one and the
agent's), a free run's prompt and sums, and the prompts of every other workflow."""

from __future__ import annotations

from pathlib import Path

import pytest
import yaml

from core import loop
from core.model_folder import load_model_folder
from core.open_lane import free_prompt, stages
from core.run_config import RunConfigError, load_run_config, resolve
from core.scoring import charge_per_input, cost_of_finishing, finishing_detail, gamma_of, network_metrics, with_gamma
from core.util import REPO_ROOT
from tests.test_stages import A

# attn-max4-v64-s0, as measured on 27 November 2026 (the agent's proof by the Lean service; the paper's two in floats)
B, C_UNIT, K, T = 220_771_393_664, 13_159, 16_775_920, 16_777_216
AGENT = {"length": 6_157_945, "certified": 16_775_920, "n_inputs": T}
CUBIC = {"length": 5_623_841, "certified": 16_321_802, "n_inputs": T}
SUBCUBIC = {"length": 1_139_185, "certified": 13_181_814, "n_inputs": T}


def _entry(gamma=None) -> dict:
    e = {"id": "attn", "n_inputs": T, "real_correct": K, "B": B, "E": 8_320}
    return e if gamma is None else {**e, "finishing_gamma": gamma}


def _unit(e) -> float:  # the test's c is the measured one, not B / T
    return gamma_of(e) * C_UNIT


def _score(point, gamma) -> float:
    return cost_of_finishing([point], K, B, _unit(_entry(gamma)))


def test_gamma_one_is_the_score_as_it_was():
    assert gamma_of(_entry()) == 1.0 == gamma_of(_entry(1))
    assert _score(AGENT, 1) == pytest.approx(35_851.47, abs=0.01)
    assert _score(CUBIC, 1) == pytest.approx(36.91, abs=0.01) and _score(SUBCUBIC, 1) == pytest.approx(4.67, abs=0.01)
    e = _entry()
    assert with_gamma([e], {"finishing_gamma": 1.0}) == [e] == with_gamma([e], {})  # nothing is added at 1
    assert with_gamma([e], {"finishing_gamma": 0.5}) == [{**e, "finishing_gamma": 0.5}] and "finishing_gamma" not in e


def test_a_smaller_gamma_favours_the_short_proof_that_certifies_less():
    """The sub-cubic proof is 5.4 times shorter than the agent's and leaves 3,594,106 correct inputs out. It wins
    once an input left out costs less than 1.40 operations: gamma below 1.061e-4. The cubic proof is never the
    best of the three."""
    saved = AGENT["length"] - SUBCUBIC["length"]
    left = K - SUBCUBIC["certified"]
    assert (saved, left) == (5_018_760, 3_594_106) and saved / left == pytest.approx(1.3964, abs=1e-4)
    crossover = saved / (C_UNIT * left)
    assert crossover == pytest.approx(1.0612e-4, rel=1e-4)
    assert _score(SUBCUBIC, crossover * 1.01) < _score(AGENT, crossover * 1.01)
    assert _score(SUBCUBIC, crossover * 0.99) > _score(AGENT, crossover * 0.99)
    assert _score(AGENT, 1e-9) == _score(AGENT, 1)  # a proof that certifies every correct input does not depend on gamma
    for gamma in (1, 1e-2, 1e-3, 1.07e-4, 1.05e-4, 5e-5, 1e-5):
        scores = {"agent": _score(AGENT, gamma), "cubic": _score(CUBIC, gamma), "subcubic": _score(SUBCUBIC, gamma)}
        assert max(scores, key=scores.get) == ("agent" if gamma > crossover else "subcubic"), (gamma, scores)
    # and what a small gamma gives away: one input certified by a forward pass scores about 1 / gamma
    one = {"length": 8_320 + C_UNIT, "certified": 1, "n_inputs": T}
    assert _score(one, 1e-4) == pytest.approx(1e4 * T / K, rel=0.01) and _score(one, 6e-6) > _score(SUBCUBIC, 6e-6)


def test_every_place_the_score_is_computed_uses_the_runs_gamma():
    e, half = _entry(), _entry(0.5)
    assert charge_per_input(e, None)[0] == B / T and charge_per_input(half, None)[0] == 0.5 * B / T
    d1, d2 = finishing_detail([CUBIC], e), finishing_detail([CUBIC], half)
    left = K - CUBIC["certified"]
    assert d1["total"] == CUBIC["length"] + (B / T) * left and d2["total"] == CUBIC["length"] + 0.5 * (B / T) * left
    assert d2["ratio"] == B / d2["total"] > d1["ratio"] and d2["per_input"] == 0.5 * B / T
    m1, m2 = network_metrics([CUBIC], {**e, "setting": "s"}), network_metrics([CUBIC], {**half, "setting": "s"})
    assert m2["cost_of_finishing"] == pytest.approx(d2["ratio"]) and m1["cost_of_finishing"] == pytest.approx(d1["ratio"])
    assert (m1["finishing_gamma"], m2["finishing_gamma"]) == (1.0, 0.5)
    record = {"length": CUBIC["length"], "certified": CUBIC["certified"]}
    assert stages.finishing_total(record, half, []) == d2["total"] and stages.finishing_total(record, e, []) == d1["total"]
    ev = {"T": T, "K": K, "E": 8_320, "B": B, "c": B / T, "gamma": 0.5, "best_F": B}
    assert free_prompt.arithmetic(ev, CUBIC["certified"], CUBIC["length"])["finishing_cost"] == d2["total"]
    assert free_prompt.arithmetic({**ev, "gamma": 1.0}, CUBIC["certified"], CUBIC["length"])["finishing_cost"] == d1["total"]
    assert free_prompt.arithmetic({k: v for k, v in ev.items() if k != "gamma"}, 1, 5)["finishing_cost"] == 5 + (B / T) * (K - 1)


def _cfg(tmp_path: Path, **top) -> Path:
    from tests.test_open_lane_compiled import project_with_the_example

    project = project_with_the_example(tmp_path)
    cfg = {"extends": str(REPO_ROOT / "config" / "pilot" / "base.yaml"), "run_id": "x", "model": "tests/max2_ladder",
           "backend": "fake", "rounds_max": 2, "runs_dir": str(tmp_path / "runs"), "networks": [A],
           "open_lane": {"lean_project": str(project), "work_dir": str(tmp_path / "work"), "workflow_mode": "free", "neutral_names": True,
                         "instance": "compiled"}, **top}
    p = tmp_path / "cfg.yaml"
    p.write_text(yaml.safe_dump(cfg))
    return p


def test_the_setting_and_what_it_needs(tmp_path, stand_in_surface):
    assert load_run_config(_cfg(tmp_path))["finishing_gamma"] == 1.0  # a run that says nothing: the score as it was
    assert load_run_config(_cfg(tmp_path, finishing_gamma=0.25))["finishing_gamma"] == 0.25
    for bad in (0, -1, "small", True, float("inf")):
        with pytest.raises(RunConfigError, match="finishing_gamma must be a number above 0"):
            load_run_config(_cfg(tmp_path, finishing_gamma=bad))
    # every workflow states gamma in its prompt, so any may be run with it; a score with no term for what a proof
    # leaves uncertified may not
    phased = yaml.safe_load(_cfg(tmp_path, finishing_gamma=0.5).read_text())
    phased["open_lane"].update(workflow_mode="python_then_lean", discovery_rounds=1)
    (tmp_path / "p.yaml").write_text(yaml.safe_dump(phased))
    assert load_run_config(tmp_path / "p.yaml")["finishing_gamma"] == 0.5
    phased["metric"] = "Q_above"
    (tmp_path / "q.yaml").write_text(yaml.safe_dump(phased))
    with pytest.raises(RunConfigError, match="finishing_gamma other than 1 needs metric: cost_of_finishing"):
        load_run_config(tmp_path / "q.yaml")


def test_a_free_runs_prompt_states_its_gamma_and_its_networks_carry_it(tmp_path, stand_in_surface):
    cfg = load_run_config(_cfg(tmp_path, finishing_gamma=0.25))
    folder = load_model_folder(resolve(cfg["model"]))
    entries = loop.select_networks(folder, cfg)
    assert [e["finishing_gamma"] for e in entries] == [0.25]
    st = free_prompt.static_values(cfg, folder, entries)
    assert st["GAMMA"] == "0.25" and free_prompt.evaluator(cfg, entries[0])["gamma"] == 0.25
    shown = free_prompt.shown_texts(cfg, folder, entries)["the free prompt's first part"]
    assert "F = L + γ × c × max(0, K − C)" in shown and ", γ=0.25.\n" in shown and "F = L + gamma * c * max(0, K - C)" in shown
    plain = loop.select_networks(folder, load_run_config(_cfg(tmp_path)))
    assert "finishing_gamma" not in plain[0] and free_prompt.static_values(load_run_config(_cfg(tmp_path)), folder, plain)["GAMMA"] == "1"


def _phased(tmp_path: Path, gamma: float) -> dict:
    raw = yaml.safe_load(_cfg(tmp_path, finishing_gamma=gamma).read_text())
    raw["open_lane"].update(workflow_mode="python_then_lean", discovery_rounds=1)
    (tmp_path / f"phased-{gamma}.yaml").write_text(yaml.safe_dump(raw))
    return load_run_config(tmp_path / f"phased-{gamma}.yaml")


def test_every_prompt_on_the_cost_of_finishing_states_its_gamma_and_reads_as_before_at_one(tmp_path, stand_in_surface):
    """The score's text of every workflow but the free one (tokens and real inputs alike): at gamma 1 the text
    every run before 7 December 2026 was given, word for word; otherwise the formula with gamma and its value."""
    from core.agent.build_prompt import fill, load_template, metric_text
    from core.open_lane import prompt, workflow

    one, quarter = _phased(tmp_path, 1.0), _phased(tmp_path, 0.25)
    folder = load_model_folder(resolve(one["model"]))
    entries = loop.select_networks(folder, quarter)
    assert [e.get("finishing_gamma") for e in entries] == [0.25]
    plain = metric_text(one, folder, loop.select_networks(folder, one))
    assert "    F(P) = length(P) + c * (correct - certified(P))\n\n" in plain and "gamma" not in plain
    assert ("F(P) is what P would cost with the rest certified by brute force: a computed figure, not a proof that was "
            "built and checked. ") in plain
    assert "a partial proof by certifying its inputs for less than brute force would. There are no budgets to aim at." in plain
    weighed = metric_text(quarter, folder, entries)
    assert "    F(P) = length(P) + gamma * c * (correct - certified(P))\n\n" in weighed
    assert "gamma = 0.25 is the weight of each correct input P leaves uncertified" in weighed
    assert "a partial proof by certifying its inputs for less than gamma * c each. There are no budgets to aim at." in weighed
    # it reaches the prompt's first part, which the run checks against what the surfaces forbid before it starts
    statics = prompt.static_values(quarter, folder, entries)
    part1 = fill(load_template(workflow.general_template(quarter))[0], statics)
    assert "gamma = 0.25 is the weight" in part1 and "F(P) = length(P) + gamma * c" in part1
    loop.check_surface(quarter, folder, entries, log=lambda *a: None)
    # on real inputs, in cells
    nets = [{"id": "n", "E": 5, "B": 100}]
    real_one = prompt.metric_text_real({"metric": "cost_of_finishing", "finishing_gamma": 1.0}, nets)
    assert "    F(P) = length(P) + c * (correct - certified(P))\n\n" in real_one and "gamma" not in real_one
    assert ("F(P) is what P would cost with every right cell it leaves charged c: a computed figure, not a proof that was "
            "built and checked. The score is") in real_one
    real_q = prompt.metric_text_real({"metric": "cost_of_finishing", "finishing_gamma": 0.25}, nets)
    assert "    F(P) = length(P) + gamma * c * (correct - certified(P))\n\n" in real_q
    assert "gamma = 0.25 is the weight of each right cell P leaves uncertified: F(P) is what P would cost with every right cell it leaves charged gamma * c" in real_q


def test_the_scoreboard_and_the_stages_price_what_is_left_out_with_gamma(tmp_path, stand_in_surface):
    from core.open_lane import prompt

    record = {"run_id": "x", "round": 1, "attempt": 0, "record_id": "r1", "network": "attn", "lane": "open", "status": "ok",
              "certified": CUBIC["certified"], "length": CUBIC["length"], "n_inputs": T, "knob": 1.0}
    left = K - CUBIC["certified"]
    for gamma, words in ((None, f"plus {left:,} inputs by brute force at {B / T:,.1f} each"),
                         (0.5, f"plus {left:,} inputs left uncertified at gamma * c = {0.5 * B / T:,.1f} each")):
        board = prompt.finishing_scoreboard([record], [{**_entry(gamma), "setting": "s"}], None)
        assert words in board, board
    nothing = prompt.finishing_scoreboard([{**record, "length": B * 2}], [{**_entry(0.5), "setting": "s"}], None)
    assert f"each input a proof leaves uncertified is charged {0.5 * B / T:,.1f}, gamma 0.5 times what brute force charges for one" in nothing
    # the seed check's network carries the run's gamma, and its result prices what is left out with it
    cfg = load_run_config(_cfg(tmp_path, finishing_gamma=0.5))
    second = {"id": "b", "setting": "v", "n_inputs": 64, "real_correct": 60, "B": 6_400, "E": 400}
    cfg["open_lane"]["seed_check"] = {"network": "b"}
    assert stages.check_network(cfg, "m", [{"id": "a", "setting": "v"}], [second])["finishing_gamma"] == 0.5
    rec = {"round": 3, "stage": "seed_check", "status": "ok", "network": "b", "record_id": "s1", "certified": 40, "length": 1_000,
           "lock": {"intact": True, "verified": True, "in_receipt": True}}
    full = stages.seed_check_result([rec], 3, second)
    half = stages.seed_check_result([rec], 3, {**second, "finishing_gamma": 0.5})
    assert full["finishing_total"] == 1_000 + 20 * 6_000 / 64 and half["finishing_total"] == 1_000 + 0.5 * 20 * 6_000 / 64
    # the locked proof's line names gamma when it is not 1; a lock written before it was recorded reads as it did
    locked = {"certified": 10, "real_correct": 60, "length": 1_000, "B": 6_400, "finishing_total": 3_000.0, "ratio": 2.133}
    assert stages.from_result(locked).endswith("(brute force: 6,400; finishing from it costs 3,000, a ratio of 2.133).")
    assert stages.from_result({**locked, "gamma": 0.5}).endswith("finishing from it costs 3,000 with gamma 0.5, a ratio of 2.133).")
