"""The open lane's OpenAI API backend (core/open_lane/openai_backend.py, ported from the level-1 pipeline) with the
API replaced by stand-ins: no request leaves the machine, and no model is asked.

What is tested: a session as a conversation with the Responses API (the session's system message, its tools as
function tools, the answer's items carried on with each tool's result); the key (its own variable, the
Authorization header only, never in a file); the budget, counted here from the reported tokens at the config's
prices; what is waited out and what stops the run; a refusal, another model, a full context; the short
environment the Lean service gets; and a whole free run with every agent of a run (the proof agent, the wrongness
agent, the supervisor, the cost agent, the code reviewer) through a server on 127.0.0.1 that stands in for the
API."""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from core import loop
from core.agent.backends import BackendError
from core.agent.backends.api import StopRun
from core.agent.backends.standin import ResponsesStandIn, function_call, message
from core.agent.build_prompt import Prompt
from core.open_lane import api_budget, backends, roles, stages
from core.open_lane.openai_backend import OpenAIToolBackend, price_of
from core.open_lane.openai_config import tool_environment
from core.open_lane.session import Session
from core.run_config import RunConfigError, defaults, merge
from core.util import REPO_ROOT
from tests import test_roles
from tests.test_open_lane import HAVE_LEAN, LEAN, base_config
from tests.test_open_lane_compiled import tool_log
from tests.test_stages import fake_project, fake_service

PROMPT = Prompt("one", "the prompt", {})
MODEL = "gpt-6.2-sol"
KEY = "sk-stand-in-0123456789"
OVER = {"backend": "openai_api", "auth": "api_key", "api_key_env": "CPL_OPENAI_KEY", "agent_model": MODEL,
        "api_retries": {"tries": 3, "first_wait_s": 1, "max_wait_s": 2, "timeout_s": 60}}
NETWORK = "max2_tiny-v8-s0"


@pytest.fixture(autouse=True)
def _surface(request):
    if request.node.get_closest_marker("real_surface") is None:
        request.getfixturevalue("stand_in_surface")


def cfg_for(tmp_path: Path, **over) -> dict:
    project = fake_project(tmp_path)
    raw = {"run_id": "openai", "model": "tests/max2_tiny", "rule_set": ["single", "skip"], "prompt_template": "open_lane_v6",
           "rounds_max": 3, "runs_dir": str(tmp_path / "runs"), "api_budget": {"run_usd": 10, "round_usd": 4}, **OVER,
           "open_lane": {"enabled": True, "lean_project": str(project), "work_dir": str(tmp_path / "work")}}
    raw.update(over)
    return merge(raw)


def usage(inp=1000, cached=0, out=100, written=0):
    return {"input_tokens": inp, "input_tokens_details": {"cached_tokens": cached, "cache_write_tokens": written},
            "output_tokens": out, "output_tokens_details": {"reasoning_tokens": 40}, "total_tokens": inp + out}


def answer(*items, model=MODEL + "-2026-10-01", status="completed", **over):
    resp = {"id": "resp_1", "object": "response", "status": status, "model": model, "output": list(items), "usage": usage(), **over}
    return 200, [{"type": "response.created", "response": {"id": "resp_1"}},
                 {"type": "response.completed" if status == "completed" else f"response.{status}", "response": resp}], "", {}


REASONING = {"type": "reasoning", "id": "rs_1", "summary": [], "encrypted_content": "gAAAA-encrypted"}
# a call of a tool the session counts (its answer is the stand-in service's, tests/test_stages.py)
CHECK = function_call("lean_check", {"path": "Candidate/A.lean", "source": "theorem t : True := trivial\n", "network": "max2_tiny-v8-s0",
                                     "claimed_count": 0}, "call_1")


@pytest.fixture
def service(monkeypatch):
    monkeypatch.setattr(Session, "_service", fake_service(448))


class Wire:
    """In place of the two HTTP calls: answers each post with the next scripted answer (the last again when they
    run out)."""
    check_key = True

    def __init__(self, answers, get=(200, "{}")):
        self.answers, self.posts, self.gets, self.get_answer = list(answers), [], [], get

    def get(self, url, headers, timeout_s=30):
        self.gets.append({"url": url, "headers": headers})
        return self.get_answer

    def post(self, url, headers, body, idle_s, deadline):
        self.posts.append({"url": url, "headers": headers, "body": json.loads(json.dumps(body))})
        out = self.answers[min(len(self.posts), len(self.answers)) - 1]
        if isinstance(out, Exception):
            raise out
        return out


def backend(tmp_path: Path, answers, cfg=None, get=(200, "{}"), **over):
    """An OpenAIToolBackend on scripted answers, bound to a stand-in run. Returns it, the wire, the waits and the
    run's folder."""
    cfg = cfg or cfg_for(tmp_path, **over)
    run = Path(cfg["runs_dir"]) / cfg["run_id"]
    run.mkdir(parents=True, exist_ok=True)
    wire, sleeps = Wire(answers, get=get), []
    b = OpenAIToolBackend(cfg, log=lambda *_: None, transport=wire, sleep=sleeps.append,
                          environ={"PATH": "/usr/bin", "CPL_OPENAI_KEY": KEY, "OPENAI_API_KEY": "sk-not-this-one"})
    b.bind(cfg, "tests/max2_tiny", [{"id": NETWORK, "setting": "v8", "n_inputs": 64}], run)
    return b, wire, sleeps, run


def respond(b, run: Path, k: int):
    where = run / f"round_{k:03d}" / "attempt_0"
    where.mkdir(parents=True, exist_ok=True)
    return b.respond(PROMPT, k - 1, where=where), where


def lines_of(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def no_key_in(folder: Path) -> None:
    for path in Path(folder).rglob("*"):
        if path.is_file():
            assert KEY not in path.read_text(errors="replace"), path


# a session ----------------------------------------------------------------------------------------------------
def test_a_session_through_the_api(tmp_path, service):
    b, wire, _, run = backend(tmp_path, [answer(REASONING, CHECK), answer(message("CLAIM: nothing yet"))])
    r, where = respond(b, run, 1)
    session = Session(where / "open_lane")
    assert r.text == "CLAIM: nothing yet" and r.meta["stop_reason"] == "end_turn" and r.meta["num_turns"] == 2
    # the key is checked once, free of charge, and goes in the Authorization header only
    assert wire.gets[0]["url"] == "https://api.openai.com/v1/models/gpt-6.2-sol"
    first, second = wire.posts[0], wire.posts[1]
    assert first["url"] == "https://api.openai.com/v1/responses" and first["headers"] == {"authorization": f"Bearer {KEY}"}
    body = first["body"]
    # the session's tools and nothing else; nothing stored at OpenAI; the reasoning comes back encrypted
    assert [t["name"] for t in body["tools"]] == list(session.tools) and all(t["type"] == "function" for t in body["tools"])
    assert body["tools"][0]["parameters"] == session.tools[body["tools"][0]["name"]]["schema"]
    assert body["store"] is False and body["include"] == ["reasoning.encrypted_content"] and body["stream"] is True
    assert body["model"] == MODEL and body["reasoning"] == {"effort": b.cfg["effort"]} and len(body["prompt_cache_key"]) == 32
    assert body["input"] == [{"role": "developer", "content": backends.SYSTEM_PROMPT}, {"role": "user", "content": PROMPT.text}]
    # the second turn carries the first answer's items as they came, and the tool's result after them
    items = second["body"]["input"]
    assert items[2] == REASONING and items[3] == CHECK
    assert items[4]["type"] == "function_call_output" and items[4]["call_id"] == "call_1"
    assert isinstance(json.loads(items[4]["output"]), dict)  # the tool's answer, as the tools' server words it
    assert session.state["used"]["lean_check"] == 1 and r.meta["tools_used"]["lean_check"] == 1
    # what it cost, by the reported tokens at the config's prices: two answers of 1000 in and 100 out
    assert r.meta["cost_usd"] == pytest.approx(2 * (1000 * 2.00 + 100 * 10.00) / 1e6)
    assert r.meta["auth"] == "api_key" and r.meta["billed_to"] == "the key in CPL_OPENAI_KEY" and r.meta["backend"] == "openai_api_tools"
    assert r.meta["models_used"] == {MODEL + "-2026-10-01": 200} and r.meta["reasoning_tokens"] == 80
    spend = lines_of(run / "spend.jsonl")
    assert [e["event"] for e in spend] == ["start", "end"] and spend[1]["cost_usd"] == pytest.approx(r.meta["cost_usd"])
    record = lines_of(where / "openai_stream_01.jsonl")
    assert [e["event"] for e in record] == ["request", "response", "response"] and record[0]["input"][1]["content"] == PROMPT.text
    # what a person reads afterwards, and the verdict on the session's context: this pipeline's own request, the run's model
    transcript = (where / "transcript.md").read_text()
    assert "## called lean_check" in transcript and "(not given by the CLI)" in transcript and "CLAIM: nothing yet" in transcript
    assert r.meta["reasoning"] == {"blocks": 1, "hidden": 1, "chars": 0}
    assert session.context() == {"verified": True, "problems": [], "runs": 1, "by": "OpenAI's API"}
    no_key_in(run)


def test_the_key_never_reaches_a_record(tmp_path):
    refused = (401, [], json.dumps({"error": {"code": "invalid_api_key", "message": f"Incorrect API key provided: {KEY}"}}), {})
    b, wire, _, run = backend(tmp_path, [refused])
    with pytest.raises(StopRun) as exc:
        respond(b, run, 1)
    assert KEY not in str(exc.value) and "CPL_OPENAI_KEY was refused" in str(exc.value)
    no_key_in(run)
    # what the try cost so far (nothing) is counted, so the budget's log has no open try
    last = lines_of(run / "spend.jsonl")[-1]
    assert last["event"] == "end" and last["cost_usd"] == 0.0
    # a tool's result that echoes the key (it cannot: the tools never see it) would still be scrubbed from what is kept
    b, wire, _, run = backend(tmp_path / "b", [answer(message(f"my key is {KEY}"))])
    r, where = respond(b, run, 1)
    assert KEY not in r.text and "<the API key>" in r.text
    no_key_in(run)


def test_the_programs_a_session_starts_get_a_short_environment_without_any_key(tmp_path, monkeypatch):
    """The tools run in the process that holds the key. The Lean service is started with a short list of variables
    (what Claude Code hands its tools' server), so no key reaches it whatever its variable is called."""
    env = tool_environment({"PATH": "/usr/bin", "HOME": "/home/x", "LC_ALL": "C", "ACCEPT_TEST_HOOK": "1", "CPL_OPENAI_KEY": KEY,
                            "CPL_ANTHROPIC_KEY": "sk-ant", "OPENAI_API_KEY": "sk-x", "ANTHROPIC_API_KEY": "sk-y", "AWS_SECRET": "z"})
    assert {k for k in env if k != "PATH"} == {"HOME", "LC_ALL", "ACCEPT_TEST_HOOK", "PYTHONDONTWRITEBYTECODE"} and env["PATH"].endswith("/usr/bin")
    seen = {}

    class Proc:
        returncode, pid = 0, 0

        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

        def communicate(self, timeout=None):
            return json.dumps({"ok": True, "messages": ""}), ""

    def popen(cmd, **kw):
        seen["env"] = kw["env"]
        return Proc()

    import core.open_lane.session as session_module

    monkeypatch.setattr(session_module.subprocess, "Popen", popen)
    b, wire, _, run = backend(tmp_path, [answer(CHECK), answer(message("done"))])
    b.environ = {**b.environ, "CPL_ANTHROPIC_KEY": "sk-ant", "HOME": "/home/x"}
    respond(b, run, 1)
    assert seen and KEY not in json.dumps(seen["env"]) and "sk-ant" not in json.dumps(seen["env"]) and "sk-not-this-one" not in json.dumps(seen["env"])
    assert seen["env"]["HOME"] == "/home/x" and not any("KEY" in k for k in seen["env"])


# the budget ---------------------------------------------------------------------------------------------------
def test_prices():
    p = {"input": 2.0, "cached_input": 0.1, "output": 10.0, "long_context": {"above_input_tokens": 272000, "input": 4.0, "cached_input": 0.2, "output": 15.0}}
    assert price_of(usage(1000, 400, 100), p) == pytest.approx((600 * 2.0 + 400 * 0.1 + 100 * 10.0) / 1e6)
    # tokens written to the cache are billed as input where the model has no price for them, at theirs where it has
    assert price_of(usage(1000, 0, 0, written=500), p) == pytest.approx(1000 * 2.0 / 1e6)
    assert price_of(usage(1000, 0, 0, written=500), {**p, "cache_write": 2.5}) == pytest.approx((500 * 2.0 + 500 * 2.5) / 1e6)
    # a request over the long-context line is billed at those prices throughout
    assert price_of(usage(300000, 100000, 1000), p) == pytest.approx((200000 * 4.0 + 100000 * 0.2 + 1000 * 15.0) / 1e6)
    assert price_of({}, p) == 0.0
    # the prices of the config are the level-1 pipeline's: a cache write at 1.25 times the input price
    prices = defaults()["openai"]["prices"]
    for model in ("gpt-6.2-astra", "gpt-6.2-sol", "gpt-6.1-terra", "gpt-6-luna"):
        assert prices[model]["cache_write"] == pytest.approx(1.25 * prices[model]["input"]), model


def test_a_session_at_its_spending_cap_keeps_what_it_did(tmp_path, service):
    costly = answer(CHECK, usage=usage(4000, 0, 400))  # $0.012 at 2 and 10 a million
    b, wire, _, run = backend(tmp_path, [costly, answer(message("never reached"))], api_budget={"run_usd": 0.02, "round_usd": 0.01})
    r, where = respond(b, run, 1)
    # the cap is checked after the answer, and the tools that answer called still ran
    assert len(wire.posts) == 1 and r.meta["stop_reason"] == "budget" and r.meta["tools_used"]["lean_check"] == 1
    assert "spending cap ($0.01)" in r.text and r.meta["api_budget"]["caps_usd"] == [0.01]
    assert api_budget.state(run, b.cfg["api_budget"])["spent"] == pytest.approx(0.012)
    # less than a cent is left of the run's two: no round can start, and one that is asked makes no request
    assert "the run's API budget is spent" in b.exhausted(run)
    r2, _ = respond(b, run, 2)
    assert len(wire.posts) == 1 and r2.meta["stop_reason"] == "budget" and r2.meta["cost_usd"] == 0.0


def test_limits_are_waited_out_in_place_and_the_rest_stops_the_run(tmp_path, service):
    limit = (429, [], json.dumps({"error": {"code": "rate_limit_exceeded", "message": "Rate limit reached"}}), {"retry-after": "1.5"})
    b, wire, sleeps, run = backend(tmp_path, [answer(CHECK), limit, ConnectionResetError("dropped"), answer(message("done"))])
    r, _ = respond(b, run, 1)
    # the same turn is asked again with the conversation as it stood: nothing of the session is lost or repeated
    assert r.text == "done" and len(wire.posts) == 4 and wire.posts[1]["body"] == wire.posts[2]["body"] == wire.posts[3]["body"]
    assert r.meta["tools_used"]["lean_check"] == 1 and len(sleeps) == 2 and 1.5 <= sleeps[0] <= 1.66 and len(r.meta["failed_tries"]) == 2
    for i, (body, words) in enumerate((
            (json.dumps({"error": {"code": "insufficient_quota", "message": "You exceeded your current quota"}}), "cannot pay"),
            (json.dumps({"error": {"code": "model_not_found", "message": "The model does not exist or you do not have access to it"}}), "cannot be used"),
            (json.dumps({"error": {"code": "invalid_request_error", "message": "Unsupported value: reasoning.effort"}}), "did not take the request"))):
        b, wire, sleeps, run = backend(tmp_path / f"stop{i}", [(429 if "quota" in body else 400, [], body, {})])
        with pytest.raises(StopRun, match=words):
            respond(b, run, 1)
        assert sleeps == []
    b, wire, sleeps, run = backend(tmp_path / "down", [(503, [], "upstream overloaded", {})])
    with pytest.raises(StopRun, match="kept failing after 3 tries"):
        respond(b, run, 1)
    assert len(wire.posts) == 3


def test_a_refusal_another_model_and_a_full_context(tmp_path, service):
    refusal = {"type": "message", "id": "m", "role": "assistant", "status": "completed", "content": [{"type": "refusal", "refusal": "I can't help with that."}]}
    b, wire, _, run = backend(tmp_path, [answer(refusal)])
    r, _ = respond(b, run, 1)
    assert r.meta["stop_reason"] == "refusal" and r.meta["stop_details"] == {"category": "I can't help with that."}
    # an answer from another model stops the run, and the session's proofs are not counted
    b, wire, _, run = backend(tmp_path / "swap", [answer(message("x"), model="gpt-6-luna-2026-05-01")])
    with pytest.raises(StopRun, match="answered with gpt-6-luna-2026-05-01 instead of gpt-6.2-sol"):
        respond(b, run, 1)
    context = Session(run / "round_001" / "attempt_0" / "open_lane").context()
    assert context["verified"] is False and context["by"] == "OpenAI's API" and "instead of gpt-6.2-sol" in context["problems"][0]
    full = (400, [], json.dumps({"error": {"code": "context_length_exceeded", "message": "Your input exceeds the context window of this model."}}), {})
    b, wire, _, run = backend(tmp_path / "full", [answer(CHECK), full])
    r, _ = respond(b, run, 1)
    assert r.meta["stop_reason"] == "context_limit" and r.meta["tools_used"]["lean_check"] == 1


def test_turns_and_time(tmp_path, service):
    b, wire, _, run = backend(tmp_path, [answer(message("thinking"), CHECK)],
                              open_lane={"enabled": True, "lean_project": str(fake_project(tmp_path)), "work_dir": str(tmp_path / "work"),
                                         "max_turns": 2})
    r, _ = respond(b, run, 1)
    assert r.meta["stop_reason"] == "turn_limit" and len(wire.posts) == 2 and r.text == "thinking\nthinking"
    b, wire, _, run = backend(tmp_path / "late", [TimeoutError("out of time")])
    r, _ = respond(b, run, 1)
    assert r.meta["stop_reason"] == "timeout" and r.meta["timed_out"] and r.text == "(the session ran out of time)"


def test_a_bad_tool_call_is_refused_not_fatal(tmp_path):
    bad = {"type": "function_call", "id": "f", "call_id": "c9", "name": "read_file", "arguments": "{not json"}
    b, wire, _, run = backend(tmp_path, [answer(bad, function_call("no_such_tool", {}, "c10")), answer(message("ok"))])
    r, _ = respond(b, run, 1)
    outs = [i for i in wire.posts[1]["body"]["input"] if i.get("type") == "function_call_output"]
    assert [o["call_id"] for o in outs] == ["c9", "c10"] and all(o["output"].startswith("refused: ") for o in outs) and r.text == "ok"


# the config ---------------------------------------------------------------------------------------------------
def test_the_config_says_who_pays_and_at_what_price(tmp_path):
    for i, (over, why) in enumerate((
            ({"auth": "login"}, "bills an API key"),
            ({"api_key_env": "OPENAI_API_KEY"}, "api_key_env must not be OPENAI_API_KEY"),
            ({"api_key_env": "CPL_ANTHROPIC_KEY"}, "reads like an Anthropic key"),
            ({"agent_model": "gpt-of-next-year"}, "no entry for the model"),
            ({"openai": {**defaults()["openai"], "request": {"store": True}}}, "cannot set"),
            ({"openai": {**defaults()["openai"], "base_url": "http://example.com/v1"}}, "must be an https address"),
            ({"openai": {**defaults()["openai"], "prices": {MODEL: {"input": 0, "output": 10}}}}, "must be a price"),
            ({"open_lane": {"enabled": False}}, "backend openai_api is for the open lane"))):
        with pytest.raises(RunConfigError, match=why):
            cfg_for(tmp_path / str(i), **over)
    cfg = cfg_for(tmp_path, openai={**defaults()["openai"], "request": {"service_tier": "priority"}})
    with pytest.raises(BackendError, match="CPL_OPENAI_KEY is not set"):
        OpenAIToolBackend(cfg, environ={"OPENAI_API_KEY": "sk-not-this-one"}, transport=Wire([]))
    with pytest.raises(BackendError, match="spaces or line breaks"):
        OpenAIToolBackend(cfg, environ={"CPL_OPENAI_KEY": KEY + "\n"}, transport=Wire([]))
    with pytest.raises(BackendError, match="refused the key"):
        OpenAIToolBackend(cfg, environ={"CPL_OPENAI_KEY": KEY}, transport=Wire([], get=(401, "no")))
    with pytest.raises(BackendError, match="cannot use the model"):
        OpenAIToolBackend(cfg, environ={"CPL_OPENAI_KEY": KEY}, transport=Wire([], get=(404, "no such model")))
    b = OpenAIToolBackend(cfg, environ={"CPL_OPENAI_KEY": KEY}, transport=Wire([]))
    assert b.request_body([], [])["service_tier"] == "priority"
    # the loop makes this backend for an open-lane run that names it
    made = {}
    import core.open_lane.openai_backend as module

    class Made(OpenAIToolBackend):
        def __init__(self, cfg, log=print):
            made["cfg"] = cfg

    orig, module.OpenAIToolBackend = module.OpenAIToolBackend, Made
    try:
        assert isinstance(loop.make_backend(cfg), Made) and made["cfg"] is cfg
    finally:
        module.OpenAIToolBackend = orig


# the real HTTP path, and a whole run -------------------------------------------------------------------------------
def test_the_real_http_path_against_a_stand_in_on_this_machine(tmp_path, service):
    """Transport itself (urllib, the event stream), the whole way: a server on 127.0.0.1 stands in for the API."""
    def answers(body, k):
        return [REASONING, CHECK] if k == 0 else [message("CLAIM: nothing")]

    with ResponsesStandIn(answers, usage=usage(2000, 500, 300), model=MODEL + "-2026-10-01") as server:
        cfg = cfg_for(tmp_path, openai={**defaults()["openai"], "base_url": server.url})
        run = Path(cfg["runs_dir"]) / cfg["run_id"]
        run.mkdir(parents=True)
        b = OpenAIToolBackend(cfg, log=lambda *_: None, environ={"PATH": "/usr/bin", "CPL_OPENAI_KEY": KEY})
        b.bind(cfg, "tests/max2_tiny", [{"id": NETWORK, "setting": "v8", "n_inputs": 64}], run)
        r, where = respond(b, run, 1)
        assert r.text == "CLAIM: nothing" and r.meta["tools_used"]["lean_check"] == 1 and len(server.requests) == 2
        assert server.headers[0]["authorization"] == f"Bearer {KEY}" and server.requests[1]["input"][4]["type"] == "function_call_output"
        assert r.meta["cost_usd"] == pytest.approx(2 * (1500 * 2.00 + 500 * 0.10 + 300 * 10.00) / 1e6)
    no_key_in(run)


def player(scripts: list[dict]):
    """For a stand-in server: plays the fake backend's scripts, one for each session in turn, each call sent as a
    function call and the script's response as the last message. Also returns what it saw of each session."""
    state = {"session": -1, "systems": [], "tools": []}

    def answers(body, k):
        items = body["input"]
        done = sum(1 for it in items if it.get("type") == "function_call_output")
        if done == 0:
            state["session"] += 1
            state["systems"].append(items[0]["content"])
            state["tools"].append([t["name"] for t in body["tools"]])
        script = scripts[state["session"]]
        if done < len(script.get("calls", [])):
            c = script["calls"][done]
            return [function_call(c["tool"], c.get("args", {}), f"call_{state['session']}_{done}")]
        return [message(script["response"])]

    return answers, state


def through_the_stand_in(monkeypatch):
    monkeypatch.setattr(loop, "git_state", lambda: {"commit": "c", "dirty": False})
    monkeypatch.setattr(loop, "make_backend", lambda cfg, log=print: OpenAIToolBackend(
        cfg, log=log, sleep=lambda s: None, environ={"PATH": os.environ.get("PATH", "/usr/bin"), "HOME": os.environ.get("HOME", "/"),
                                                     "CPL_OPENAI_KEY": KEY}))


@pytest.mark.real_surface
@pytest.mark.skipif(not HAVE_LEAN, reason="the Lean project with a built acceptcheck is not next to this repository")
def test_the_real_lean_service_under_the_api_backend(tmp_path, monkeypatch):
    """The run of tests/test_open_lane.py on the real Lean service (a scored brute-force proof and a lemma), with
    the model's part sent through a stand-in for the API: the service, started by this process with the short
    environment, compiles and scores as it does under the other backends."""
    import yaml

    from core.open_lane.backends import FakeToolBackend

    files = [REPO_ROOT / "tests" / "open_lane" / "scored_brute.json", REPO_ROOT / "tests" / "open_lane" / "nothing.json"]
    scripts = [FakeToolBackend._resolve(json.loads(f.read_text()), f.parent, LEAN) for f in files]
    answers, state = player(scripts)
    through_the_stand_in(monkeypatch)
    with ResponsesStandIn(answers, model=MODEL) as server:
        raw = {**base_config(tmp_path, []), **OVER, "rounds_max": 2, "api_budget": {"run_usd": 5, "round_usd": 2},
               "openai": {**defaults()["openai"], "base_url": server.url}}
        cfg_path = tmp_path / "run.yaml"
        cfg_path.write_text(yaml.safe_dump(raw))
        lines = []
        ctx = loop.start(cfg_path, log=lines.append)
        loop.drive(ctx)
    records = ctx.run.read_archive()
    ok = [r for r in records if r["status"] == "ok"]
    assert len(ok) == 1 and ok[0]["certified"] == 64 and ok[0]["length"] == 4112 and ok[0]["checked_by"] == "lean", lines
    assert ok[0]["offered"] == {"clean": True, "uses": [], "count": 0} and len([r for r in records if r["status"] == "lemma"]) == 1
    meta = ctx.run.read(1, "attempt_0/response_meta.json")
    assert meta["backend"] == "openai_api_tools" and meta["tools_used"] == {"lean_check": 1, "submit_candidate": 2, "run_python": 1}
    assert Session(ctx.run.round_path(1) / "attempt_0" / "open_lane").context()["verified"] is True
    no_key_in(ctx.run.path)


def test_a_whole_free_run_with_every_agent_through_the_api_backend(tmp_path, monkeypatch):
    """The loop itself with backend openai_api, on the run of tests/test_roles.py: the proof agent, the wrongness
    agent twice, the supervisor twice, the lock, the cost agent and the code reviewer, each a conversation with a
    server on 127.0.0.1 that stands in for the API and sends that test's calls as function calls."""
    scripts = test_roles._scripts()
    answers, state = player(scripts)

    through_the_stand_in(monkeypatch)
    with ResponsesStandIn(answers, usage=usage(3000, 1000, 200), model=MODEL) as server:
        config = {**OVER, "api_budget": {"run_usd": 5, "round_usd": 2}, "openai": {**defaults()["openai"], "base_url": server.url}}
        ctx, lines, seen = test_roles._run(tmp_path, monkeypatch, scripts, config=config,
                                           wrongness=2, supervisor=2, cost=True, code_review=True, scaling=False)
        loop.drive(ctx)
        requests = list(server.requests)
    run = ctx.run
    text = "\n".join(lines)
    assert run.done_rounds() == [0, 1, 2, 3, 4, 5, 6, 7], text
    assert f"billed to the API key in CPL_OPENAI_KEY: at most $5.00 for the run and $2.00 for a round, by this pipeline's count" in text
    # the sessions, in order, each with its own system message and the free session's seven tools
    assert state["systems"] == [backends.FREE_SYSTEM_PROMPT, roles.SYSTEM_PROMPTS[roles.WRONGNESS], roles.SYSTEM_PROMPTS[roles.WRONGNESS],
                                roles.SYSTEM_PROMPTS[roles.SUPERVISOR], roles.SYSTEM_PROMPTS[roles.SUPERVISOR],
                                roles.SYSTEM_PROMPTS[roles.COST], roles.SYSTEM_PROMPTS[roles.CODE_REVIEW]]
    assert all("research_write" in names and "submit_candidate" in names and len(names) == 7 for names in state["tools"]), state["tools"]
    # the run went as it goes on the fake backend: the proofs, the stages, the lock, the report
    st = stages.read_state(run)
    assert {name: stages.rounds_of(s) for name, s in st["stages"].items()} == {"wrongness": [2, 3], "supervisor": [4, 5], "cost": [6], "code_review": [7]}
    assert st["lock"] == "taken" and st["covered"]["verdict"]["describes"] is True and st["covered_wrong"]["verdict"]["describes"] is True
    res = st["stages"]["wrongness"]["result"]
    assert (res["C"], res["most_wrong"], res["scored"]) == (test_roles.RIGHT, test_roles.WRONG, 1)
    assert st["stages"]["supervisor"]["result"]["review"] == "the open inputs are the ties."
    assert "open 14" in tool_log(run, 5)[1]["outcome"]["output"]  # the supervisor's second round, on the inputs no proof settles
    assert st["stages"]["cost"]["result"]["formula"]["agrees"] is True and st["stages"]["code_review"]["result"]["verdict"] == "clean"
    assert [c["tool"] for c in tool_log(run, 1)] == ["run_python", "lean_check", "submit_candidate"]
    report = "\n".join(stages.report_lines(run))
    for said in ("### Proofs of wrong inputs", "### The supervisor", "### The cost at every size", "### The reading of the checker"):
        assert said in report, said
    # the supervisor reads the sessions before it, their transcripts included: this backend writes one
    p4 = run.read(4, "prompt.md")
    assert "Run/round_001/transcript.md" in p4 and (run.round_path(1) / "attempt_0" / "transcript.md").is_file()
    # the agent's side keeps the neutral names: nothing sent to the API names the network or its model folder
    sent = json.dumps(requests)
    assert test_roles.NET not in sent and "rnn2nd" not in sent and "Network: model." in sent
    # every session is in the budget's log, at the stand-in's usage and the config's prices, and the key is in no file
    spend = lines_of(run.path / "spend.jsonl")
    ends = [e for e in spend if e["event"] == "end"]
    assert len(ends) == 7 and all(e["cost_usd"] > 0 for e in ends)
    per_answer = (2000 * 2.00 + 1000 * 0.10 + 200 * 10.00) / 1e6
    assert sum(e["cost_usd"] for e in ends) == pytest.approx(len(requests) * per_answer)
    meta = run.read(1, "attempt_0/response_meta.json")
    assert meta["backend"] == "openai_api_tools" and meta["cost_usd"] == pytest.approx(4 * per_answer) and meta["submissions"] == 1
    no_key_in(run.path)
