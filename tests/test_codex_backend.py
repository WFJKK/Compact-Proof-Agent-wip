"""The open lane's Codex backend (core/open_lane/codex_backend.py, ported from the level-1 pipeline): with the CLI
replaced by a stand-in, and, where the Codex CLI is installed, the CLI itself against a stand-in for the API on
this machine. No model is called either way."""

from __future__ import annotations

import json
import os
import shutil
from pathlib import Path
from types import SimpleNamespace

import pytest

from core import loop
from core.agent.backends import BackendError
from core.agent.backends.api import StopRun
from core.agent.backends.standin import ResponsesStandIn, message
from core.agent.build_prompt import Prompt
from core.open_lane import backends
from core.open_lane.codex_backend import ALLOWED_TOOLS, CodexToolBackend, parse_events, provider_switches, tool_names
from core.open_lane.session import Session
from core.run_config import RunConfigError, merge
from core.util import REPO_ROOT
from tests.test_open_lane import HAVE_LEAN, LEAN, base_config
from tests.test_stages import fake_project, fake_service

MODEL = "gpt-6.2-astra"
NETWORK = "max2_tiny-v8-s0"
PROMPT = Prompt("one", "the prompt", {})
FIVE = ["lean_check", "run_python", "search_library", "read_file", "submit_candidate"]


@pytest.fixture(autouse=True)
def _surface(request):
    if request.node.get_closest_marker("real_surface") is None:
        request.getfixturevalue("stand_in_surface")


def cfg_for(tmp_path: Path, **over) -> dict:
    project = fake_project(tmp_path)
    raw = {"run_id": "codex", "model": "tests/max2_tiny", "backend": "codex", "rule_set": ["single", "skip"],
           "prompt_template": "open_lane_v6", "agent_model": MODEL, "rounds_max": 3, "runs_dir": str(tmp_path / "runs"),
           "api_retries": {"tries": 3, "first_wait_s": 1, "max_wait_s": 2, "timeout_s": 60},
           "open_lane": {"enabled": True, "lean_project": str(project), "work_dir": str(tmp_path / "work")}}
    raw.update(over)
    return merge(raw)


def item(kind, **fields):
    return {"type": "item.completed", "item": {"id": "item_1", "type": kind, **fields}}


DONE = {"type": "turn.completed", "usage": {"input_tokens": 3000, "cached_input_tokens": 1000, "cache_write_input_tokens": 0,
                                           "output_tokens": 200, "reasoning_output_tokens": 80}}
START = {"type": "thread.started", "thread_id": "thread-1"}
ENVIRON = {"PATH": "/usr/bin", "HOME": "/home/x", "OPENAI_API_KEY": "sk-not-for-the-cli", "CODEX_API_KEY": "sk-nor-this",
           "CPL_ANTHROPIC_KEY": "sk-ant-nor-this", "CPL_OPENAI_KEY": "sk-nor-this-one", "HTTPS_PROXY": "http://user:secret@proxy:1"}


def backend(tmp_path: Path, outputs, cfg=None, environ=None, **over):
    """A backend whose CLI answers with the given event lists in turn, bound to a stand-in run; returns it, the
    calls, the waits and the run's folder."""
    cfg = cfg or cfg_for(tmp_path, **over)
    run = Path(cfg["runs_dir"]) / cfg["run_id"]
    run.mkdir(parents=True, exist_ok=True)
    calls, sleeps = [], []

    def runner(cmd, prompt_text, env, cwd, timeout_s, max_tool_calls=None):
        calls.append({"cmd": cmd, "prompt": prompt_text, "env": env, "timeout": timeout_s, "max_tool_calls": max_tool_calls})
        out = outputs[min(len(calls), len(outputs)) - 1]
        lines, rc, stopped = out if isinstance(out, tuple) else (out, 0, None)
        return SimpleNamespace(stdout="\n".join(json.dumps(x) for x in lines), stderr="", returncode=rc, stopped=stopped)

    b = CodexToolBackend(cfg, log=lambda *_: None, runner=runner, sleep=sleeps.append, environ=environ or ENVIRON)
    b.bind(cfg, "tests/max2_tiny", [{"id": NETWORK, "setting": "v8", "n_inputs": 64}], run)
    return b, calls, sleeps, run


def respond(b, run: Path, k: int):
    where = run / f"round_{k:03d}" / "attempt_0"
    where.mkdir(parents=True, exist_ok=True)
    return b.respond(PROMPT, k - 1, where=where), where


def test_a_session_through_the_cli(tmp_path):
    b, calls, _, run = backend(tmp_path, [[START, item("reasoning", text="first the weights"), item("agent_message", text="Working."),
                                           item("mcp_tool_call", server="cpl", tool="search_library", arguments={"query": "numCorrect"}, status="completed"),
                                           item("agent_message", text="CLAIM: nothing"), DONE]])
    r, where = respond(b, run, 1)
    session = Session(where / "open_lane")
    assert r.text == "Working.\nCLAIM: nothing" and r.meta["stop_reason"] == "end_turn" and r.meta["backend"] == "codex_tools"
    cmd, env = calls[0]["cmd"], calls[0]["env"]
    ol = b.cfg["open_lane"]
    assert calls[0]["prompt"] == PROMPT.text and calls[0]["timeout"] == ol["worker_seconds"] and calls[0]["max_tool_calls"] == ol["max_turns"]
    assert cmd[:3] == ["codex", "exec", "--json"] and cmd[-1] == "-" and cmd[cmd.index("-m") + 1] == MODEL and cmd[cmd.index("-s") + 1] == "read-only"
    for flag in ("--ephemeral", "--skip-git-repo-check", "--ignore-user-config", "--ignore-rules"):
        assert flag in cmd
    off = [cmd[i + 1] for i, a in enumerate(cmd) if a == "--disable"]
    assert {"shell_tool", "unified_exec", "view_image", "apps", "plugins", "browser_use", "computer_use", "image_generation"} <= set(off)
    settings = [cmd[i + 1] for i, a in enumerate(cmd) if a == "-c"]
    for s in ('web_search="disabled"', 'forced_login_method="chatgpt"', "include_environment_context=false", "skills.include_instructions=false",
              "project_doc_max_bytes=0", 'features.code_mode={direct_only_tool_namespaces=["mcp__cpl"]}',
              "features.multi_agent_v2={disable_native_tools=true}", f'model_reasoning_effort="{b.cfg["effort"]}"',
              "mcp_servers.cpl.enabled_tools=" + json.dumps(FIVE), 'mcp_servers.cpl.default_tools_approval_mode="approve"'):
        assert s in settings, s
    # the session's system message replaces the CLI's own instructions
    assert f'model_instructions_file="{where / "codex_instructions.md"}"' in settings
    assert (where / "codex_instructions.md").read_text() == backends.SYSTEM_PROMPT
    # the tools' server is the one Claude Code is given; it drops every key variable before it starts anything
    args = next(s for s in settings if s.startswith("mcp_servers.cpl.args="))
    assert str(session.path) in args and "core.open_lane.mcp_server" in args and "os.environ.pop" in args
    for var in ("OPENAI_API_KEY", "CODEX_API_KEY", "ANTHROPIC_API_KEY", "CPL_ANTHROPIC_KEY"):
        assert f"'{var}'" in args, var
    # no key reaches the CLI, whatever its variable is called: it can only use the ChatGPT login. A proxy's address
    # reaches the CLI, which needs the network, and is on no command line
    assert set(env) <= {"PATH", "HOME", "HTTPS_PROXY", "PYTHONDONTWRITEBYTECODE"} and "secret" not in " ".join(cmd) and "sk-" not in " ".join(cmd)
    assert r.meta["auth"] == "login" and r.meta["cost_usd"] == 0.0 and r.meta["billed_to"] == "none"
    assert r.meta["input_tokens"] == 2000 and r.meta["cache_read_input_tokens"] == 1000 and r.meta["output_tokens"] == 200
    assert r.meta["num_turns"] == 1 and r.meta["source"] == "thread-1" and r.meta["reasoning"] == {"blocks": 1, "hidden": 0, "chars": 17}
    assert (where / "codex_stream_01.jsonl").read_text().count("\n") == 5
    transcript = (where / "transcript.md").read_text()
    assert "first the weights" in transcript and "## called search_library" in transcript and "CLAIM: nothing" in transcript
    assert session.context() == {"verified": True, "problems": [], "runs": 1, "by": "the Codex CLI"}
    assert not hasattr(b, "isolation")  # the loop's record of Claude Code's check is not this backend's


def test_a_tool_outside_the_sessions_stops_the_run_and_the_session_is_not_counted(tmp_path):
    for i, (foreign, words) in enumerate(((item("command_execution", command="cat README.md", status="completed"), "command execution"),
                                          (item("web_search", query="x"), "web search"),
                                          (item("mcp_tool_call", server="drive", tool="read", status="completed"), "the tool server 'drive'"))):
        b, _, _, run = backend(tmp_path / str(i), [[START, foreign, item("agent_message", text="done"), DONE]])
        with pytest.raises(StopRun, match=words):
            respond(b, run, 1)
        context = Session(run / "round_001" / "attempt_0" / "open_lane").context()
        assert context["verified"] is False and context["by"] == "the Codex CLI" and "does not allow" in context["problems"][0]


def test_limits_are_waited_out_and_logins_are_not(tmp_path):
    limit = ([START, {"type": "turn.failed", "error": {"message": "You've hit your usage limit. Try again at 3:15 PM."}}], 1, None)
    b, calls, sleeps, run = backend(tmp_path, [limit, limit, [START, item("agent_message", text="ok"), DONE]])
    r, where = respond(b, run, 1)
    assert r.text == "ok" and len(calls) == 3 and len(sleeps) == 2 and len(r.meta["failed_tries"]) == 2
    assert sorted(p.name for p in where.glob("codex_stream_*.jsonl")) == ["codex_stream_01.jsonl", "codex_stream_02.jsonl", "codex_stream_03.jsonl"]
    b, calls, sleeps, run = backend(tmp_path / "a", [([{"type": "error", "message": "401 Unauthorized: please log in again"}], 1, None)])
    with pytest.raises(StopRun, match="login problem"):
        respond(b, run, 1)
    assert sleeps == []
    b, calls, sleeps, run = backend(tmp_path / "b", [([{"type": "turn.failed", "error": {"message": "The 'gpt-x' model is not supported when using Codex with a ChatGPT account."}}], 1, None)])
    with pytest.raises(StopRun, match="cannot be used under this login"):
        respond(b, run, 1)
    b, calls, sleeps, run = backend(tmp_path / "c", [([{"type": "error", "message": "stream disconnected"}], 1, None)])
    with pytest.raises(StopRun, match="kept failing after 3 tries"):
        respond(b, run, 1)


def test_a_session_out_of_time_or_turns_keeps_what_it_did(tmp_path):
    b, _, _, run = backend(tmp_path, [([START, item("agent_message", text="so far")], -15, "timeout")])
    r, _ = respond(b, run, 1)
    assert r.meta["stop_reason"] == "timeout" and r.meta["timed_out"] and r.text.endswith("so far") and "ran out of time" in r.text
    b, _, _, run = backend(tmp_path / "turns", [([START, item("agent_message", text="so far")], -15, "turn_limit")])
    r, _ = respond(b, run, 1)
    assert r.meta["stop_reason"] == "turn_limit" and r.text == "so far"


def test_a_key_is_not_this_backends_way_to_pay(tmp_path):
    with pytest.raises(RunConfigError, match="ChatGPT login only"):
        cfg_for(tmp_path, auth="api_key")
    with pytest.raises(RunConfigError, match="backend codex is for the open lane"):
        cfg_for(tmp_path / "x", open_lane={"enabled": False})
    with pytest.raises(RunConfigError, match="codex_command must name the Codex executable"):
        cfg_for(tmp_path / "y", codex_command="")
    cfg = cfg_for(tmp_path)
    b, _, _, _ = backend(tmp_path, [[DONE]], cfg={**cfg, "codex_home": str(tmp_path / "home")})
    assert b.env["CODEX_HOME"] == str(tmp_path / "home") and b.home == tmp_path / "home"
    # the loop makes this backend for an open-lane run that names it; a machine without the CLI says so before the run
    with pytest.raises(BackendError, match="is not installed or not on PATH"):
        loop.make_backend({**cfg, "codex_command": "no-such-codex-cli"})


def test_reading_events_and_requests():
    got = parse_events("\n".join(json.dumps(x) for x in [START, item("file_change", changes=[]), item("mcp_tool_call", server="cpl", tool="submit_candidate"), DONE]) + "\nnot json")
    assert got["completed"] and got["tool_calls"] == 1 and got["foreign"] == ["file change"] and got["thread"] == "thread-1"
    body = {"tools": [{"type": "function", "name": "apply_patch"}, {"type": "namespace", "name": "mcp__cpl", "tools": [{"type": "function", "name": "run_python"}]}],
            "input": [{"type": "additional_tools", "tools": [{"type": "namespace", "name": "functions", "tools": [{"type": "custom", "name": "exec"}]}, {"type": "web_search"}]}]}
    assert tool_names(body) == ["apply_patch", "mcp__cpl.run_python", "functions.exec", "web_search"]


# With the Codex CLI itself, where it is installed: what it would send a model, read by a stand-in on this machine.
CODEX = shutil.which("codex")
needs_cli = pytest.mark.skipif(CODEX is None, reason="the Codex CLI is not installed")


def real(tmp_path, model=MODEL, cfg=None, **kw):
    home = tmp_path / "codex-home"
    home.mkdir(exist_ok=True)
    cfg = {**(cfg or cfg_for(tmp_path, agent_model=model)), "codex_home": str(home)}
    run = Path(cfg["runs_dir"]) / cfg["run_id"]
    where = run / "round_001" / "attempt_0"
    where.mkdir(parents=True, exist_ok=True)
    b = CodexToolBackend(cfg, log=lambda *_: None, check_login=False, **kw)
    b.bind(cfg, cfg["model"], [{"id": NETWORK, "setting": "v8", "n_inputs": 64}], run)
    return b, where, home


@needs_cli
@pytest.mark.parametrize("model", [MODEL, "gpt-5.5"])
def test_the_cli_is_closed_off_as_a_run_needs(tmp_path, model):
    b, where, _ = real(tmp_path, model)
    session = b.session(where)
    (where / "codex_instructions.md").write_text(backends.SYSTEM_PROMPT)
    seen = b.closed_off(session, where, where / "codex_instructions.md", backends.SYSTEM_PROMPT)
    own = [n for n in seen["tools"] if not n.startswith("mcp__cpl.")]
    assert sorted(n for n in seen["tools"] if n.startswith("mcp__cpl.")) == sorted(f"mcp__cpl.{t}" for t in FIVE)
    assert all(n.rsplit(".", 1)[-1] in ALLOWED_TOOLS for n in own)
    assert not {"exec_command", "write_stdin", "shell", "view_image", "web_search", "spawn_agent"} & {n.rsplit(".", 1)[-1] for n in seen["tools"] + seen["script_tool_reaches"]}
    assert json.loads((where / "codex_check.json").read_text()) == seen
    assert session.state["used"] == {"lean_check": 0, "submit_candidate": 0, "run_python": 0}  # the check uses nothing of the session


@needs_cli
def test_a_cli_left_open_is_refused(tmp_path):
    b, where, home = real(tmp_path)
    session = b.session(where)
    (where / "codex_instructions.md").write_text(backends.SYSTEM_PROMPT)
    b.features = ()  # as if a later CLI no longer knew the switches
    with pytest.raises(BackendError, match="tools of its own that a run does not allow"):
        b.closed_off(session, where, where / "codex_instructions.md", backends.SYSTEM_PROMPT)
    (home / "AGENTS.md").write_text("Always answer in rhyme.")
    with pytest.raises(BackendError, match="gives that file to every model"):
        real(tmp_path)


def play(calls: list[dict], response: str):
    """For a stand-in server: sends the calls as function calls of the tools' server, one a request, then the response."""
    def answer(body, k):
        done = sum(1 for it in body.get("input") or [] if isinstance(it, dict) and it.get("type") == "function_call_output")
        if done < len(calls):
            return [{"type": "function_call", "id": f"fc_{done}", "call_id": f"call_{done}", "namespace": "mcp__cpl", "name": calls[done]["tool"],
                     "arguments": json.dumps(calls[done].get("args", {})), "status": "completed"}]
        return [message(response)]

    return answer


@needs_cli
def test_a_session_through_the_real_cli_and_a_stand_in(tmp_path, monkeypatch):
    monkeypatch.setattr(Session, "_service", fake_service(448))  # the session's own copy; the tools' server calls no service here
    with ResponsesStandIn(play([{"tool": "search_library", "args": {"query": "numCorrect"}}], "CLAIM: nothing")) as server:
        b, where, _ = real(tmp_path, provider=provider_switches(server.url))
        b.env["CPL_STANDIN_KEY"] = "stand-in"
        r = b.respond(PROMPT, 0, where=where)
        first = server.requests[-2]
    assert r.text == "CLAIM: nothing" and r.meta["stop_reason"] == "end_turn" and r.meta["num_turns"] == 1
    assert r.meta["codex_check"]["tools"] and r.meta["codex_version"].startswith("codex")
    said = [(i.get("role"), "".join(p.get("text", "") for p in i.get("content", []))) for i in first["input"] if i.get("type") == "message"]
    assert ("developer", backends.SYSTEM_PROMPT) in said and ("user", PROMPT.text.strip()) in [(role, t.strip()) for role, t in said]
    log = [json.loads(line) for line in (where / "open_lane" / "tools.jsonl").read_text().splitlines()]
    assert [e["tool"] for e in log] == ["search_library"]  # the call reached the session, through the tools' server
    assert Session(where / "open_lane").context()["verified"] is True


@needs_cli
@pytest.mark.real_surface
@pytest.mark.skipif(not HAVE_LEAN, reason="the Lean project with a built acceptcheck is not next to this repository")
def test_the_real_lean_service_under_the_real_cli(tmp_path, monkeypatch):
    """The run of tests/test_open_lane.py on the real Lean service (a scored brute-force proof and a lemma), through
    the Codex CLI itself and its tools' server, with a stand-in on this machine in place of OpenAI's API."""
    import yaml

    from core.open_lane.backends import FakeToolBackend

    files = [REPO_ROOT / "tests" / "open_lane" / "scored_brute.json", REPO_ROOT / "tests" / "open_lane" / "nothing.json"]
    scripts = [FakeToolBackend._resolve(json.loads(f.read_text()), f.parent, LEAN) for f in files]
    state = {"session": -1}

    def answers(body, k):
        done = sum(1 for it in body.get("input") or [] if isinstance(it, dict) and it.get("type") == "function_call_output")
        marker = any("CPL-ISOLATION-CHECK" in json.dumps(it) for it in body.get("input") or [])
        if marker:  # the backend's own check of the CLI, before the first session
            return [message("ok")]
        if done == 0:
            state["session"] += 1
        script = scripts[min(state["session"], len(scripts) - 1)]
        return play(script.get("calls", []), script["response"])(body, k)

    home = tmp_path / "codex-home"
    home.mkdir()
    monkeypatch.setattr(loop, "git_state", lambda: {"commit": "c", "dirty": False})
    with ResponsesStandIn(answers) as server:
        def make(cfg, log=print):
            b = CodexToolBackend(cfg, log=log, sleep=lambda s: None, check_login=False, provider=provider_switches(server.url))
            b.env["CPL_STANDIN_KEY"] = "stand-in"
            return b

        monkeypatch.setattr(loop, "make_backend", make)
        raw = {**base_config(tmp_path, []), "backend": "codex", "agent_model": MODEL, "rounds_max": 2, "codex_home": str(home),
               "codex_command": CODEX}
        cfg_path = tmp_path / "run.yaml"
        cfg_path.write_text(yaml.safe_dump(raw))
        lines = []
        ctx = loop.start(cfg_path, log=lines.append)
        loop.drive(ctx)
    records = ctx.run.read_archive()
    ok = [r for r in records if r["status"] == "ok"]
    assert len(ok) == 1 and ok[0]["certified"] == 64 and ok[0]["length"] == 4112 and ok[0]["checked_by"] == "lean", lines
    meta = ctx.run.read(1, "attempt_0/response_meta.json")
    assert meta["backend"] == "codex_tools" and meta["tools_used"] == {"lean_check": 1, "submit_candidate": 2, "run_python": 1}
    assert meta["codex_check"]["script_tool_reaches"] is not None and (ctx.run.round_path(1) / "attempt_0" / "codex_check.json").is_file()
    assert any("closed off as a run needs" in line for line in lines), lines
