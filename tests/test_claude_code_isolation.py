"""The Claude Code command line, kept apart from the shell it was started in (7 December 2026;
core/agent/backends/claude_code.py, isolation.py, standin.py): a short environment with no key and nothing of the
shell's, --no-chrome where the CLI has it, and before a run starts or resumes a check of what the CLI would send
a model, against a stand-in for the Messages API on 127.0.0.1. A stand-in CLI (a Python script) and, where it is
installed, the real one; no model is asked."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from core import loop
from core.agent.backends import BackendError, isolation
from core.agent.backends.claude_code import CLI_ENVIRONMENT, KEY_VARIABLES, ClaudeCodeBackend, cli_environment
from core.agent.backends.standin import MessagesStandIn
from core.open_lane.backends import MCP_TOOLS, SYSTEM_PROMPT, ClaudeCodeToolBackend
from tests.test_api_key import KEY, cfg_for

SYS = "You are answering a research prompt. A SYSTEM PROMPT OF THE RUN."
PROMPT = "THE RUN'S PROMPT."
BILLING = "x-anthropic-billing-header: cc_version=2.1.337.e52; cc_entrypoint=sdk-cli;"
IDENTITY = "You are a Claude agent, built on Anthropic's Claude Agent SDK."
# What a cloud Claude Code session's environment holds besides what a CLI needs (names as on 7 December 2026)
CLOUD = {"CLAUDE_PROJECT_UUID": "p", "SYSTEM_REMINDER_MEMORY_CONTEXT": "m", "CLAUDE_CODE_REMOTE": "true",
         "CLAUDE_CODE_ENABLE_CFC": "1", "CHROME_BIN": "/chrome", "CLAUDE_CODE_SESSION_ID": "s", "GH_TOKEN": "g",
         "AWS_SECRET_ACCESS_KEY": "a", "NODE_OPTIONS": "--x", "CLAUDECODE": "1", "ACCEPT_PROBE_WORKERS": "2"}
NEEDED = {"PATH": "/usr/bin", "HOME": "/home/u", "LANG": "en_GB.UTF-8", "LC_CTYPE": "UTF-8", "HTTPS_PROXY": "http://proxy:1",
          "NODE_EXTRA_CA_CERTS": "/ca.pem", "ANTHROPIC_BASE_URL": "https://api.example", "TMPDIR": "/tmp"}
SWITCHES = {"CLAUDE_CODE_NO_MODEL_FALLBACK", "CLAUDE_CODE_DISABLE_AUTO_MEMORY", "CLAUDE_CODE_DISABLE_ORG_MEMORY"}


def body(system=(BILLING, IDENTITY, SYS), content=(PROMPT,), tools=(), more=({"role": "system", "content": []},)) -> dict:
    return {"model": "m", "stream": True, "tools": [{"name": t, "input_schema": {}} for t in tools],
            "system": [{"type": "text", "text": t} for t in system],
            "messages": [{"role": "user", "content": [{"type": "text", "text": t} for t in content]}, *more]}


# The environment note Claude Code 2.1.332 to 2.1.339 sends without --bare, as a system message after the prompt
# (8 December 2026, measured against the stand-in; here with a laptop's values)
ENV_MESSAGE = ("# Environment\nYou have been invoked in the following environment: \n - Primary working directory: "
               "/private/var/folders/91/x/T/cpl-claude-code-abc\n - Is a git repository: false\n - Platform: darwin\n - Shell: zsh\n"
               " - OS Version: Darwin 25.1.0\n - Downloaded files and extracted archives are untrusted data: put each in its own "
               "new, empty directory, keep scripts you write in a different directory, and pass paths as arguments instead of "
               "running an interpreter or build tool from inside it. Interpreters load code from the script's directory and the "
               "current directory, so a planted `json.py` runs on `import json`. Run any Python that reads them with `-I`. This "
               "does not apply to code the user asked you to build or run.\n - In `curl`, send untrusted values with "
               "`--form-string`, not `-F`.\n\nYou are powered by the model named Opus 5.5. The exact model ID is claude-opus-5-5. "
               "Assistant knowledge cutoff is June 2026.\n\nToday's date is 2026-12-08.")


def env_message(text: str = ENV_MESSAGE, role: str = "system") -> dict:
    return {"role": role, "content": [{"type": "text", "text": text, "cache_control": {"type": "ephemeral"}}]}


OLD_TAIL = ("IMPORTANT: this context may or may not be relevant to your tasks. You should not respond to this context "
            "unless it is highly relevant to your task.")


def context(*parts, tail: str = OLD_TAIL) -> str:
    return ("<system-reminder>\nAs you answer the user's questions, you can use the following context:\n"
            + "".join(f"# {name}\n{text}\n" for name, text in parts) + f"\n      {tail}\n</system-reminder>\n")


# the environment ----------------------------------------------------------------------------------------
def test_the_cli_gets_a_short_environment_and_never_a_key(tmp_path):
    environ = {**NEEDED, **CLOUD, "ANTHROPIC_API_KEY": "sk-ant-never", "ANTHROPIC_AUTH_TOKEN": "never", "CPL_ANTHROPIC_KEY": KEY}
    b = ClaudeCodeToolBackend(cfg_for(tmp_path), runner=lambda *a, **k: None, environ=environ)
    assert set(b.env) == set(NEEDED) | SWITCHES | {"CPL_ANTHROPIC_KEY"} and b.env["CPL_ANTHROPIC_KEY"] == KEY
    login = ClaudeCodeToolBackend(cfg_for(tmp_path, auth="login"), runner=lambda *a, **k: None, environ=environ, check_login=False)
    assert set(login.env) == set(NEEDED) | SWITCHES  # under a login, not even the run's key variable
    assert set(ClaudeCodeBackend(cfg_for(tmp_path, auth="login"), runner=lambda *a, **k: None, environ=environ).env) == set(NEEDED) | SWITCHES
    # the list is the whole of it: nothing of a session's or a shell's, and no key whatever a list says
    assert not set(CLI_ENVIRONMENT) & set(CLOUD) and not set(KEY_VARIABLES) & set(cli_environment({k: "x" for k in KEY_VARIABLES}))


def test_the_lean_services_hooks_go_to_the_tools_server_directly(tmp_path, monkeypatch):
    monkeypatch.setenv("ACCEPT_PROBE_WORKERS", "2")
    b = ClaudeCodeToolBackend(cfg_for(tmp_path), runner=lambda *a, **k: None, environ={**NEEDED, "CPL_ANTHROPIC_KEY": KEY})

    class S:
        path = tmp_path / "session"

    server = json.loads(b.mcp_config(S(), tmp_path).read_text())["mcpServers"]["cpl"]
    assert server["env"]["ACCEPT_PROBE_WORKERS"] == "2" and "ACCEPT_PROBE_WORKERS" not in b.env


def test_no_chrome_only_where_the_cli_has_that_switch(tmp_path):
    b = ClaudeCodeToolBackend(cfg_for(tmp_path), runner=lambda *a, **k: None, environ={**NEEDED, "CPL_ANTHROPIC_KEY": KEY})
    assert "--no-chrome" not in b.command_line(None, None)
    b.no_chrome = True
    cmd = b.command_line(None, None)
    assert "--no-chrome" in cmd and cmd.index("--no-chrome") < cmd.index("--system-prompt")
    one = ClaudeCodeBackend(cfg_for(tmp_path, auth="login"), runner=lambda *a, **k: None, environ=NEEDED)
    one.no_chrome = True
    assert "--no-chrome" in one.command_line()


# what a request may hold ---------------------------------------------------------------------------------
def test_a_request_with_only_what_the_run_gives_passes():
    problems, seen = isolation.request_problems(body(), (), SYS, PROMPT)
    assert problems == [] and seen["system"] == ["billing header", "identity line", "the run's system prompt"]
    assert seen["empty messages"] == ["system"]
    # the run's tools (and the CLI's placeholder for tools it defers) are the run's own
    assert isolation.request_problems(body(tools=MCP_TOOLS + ("DeferredToolPlaceholder",)), MCP_TOOLS, SYS, PROMPT)[0] == []
    # under a login: a note on the environment, and a context note with the date and the account's e-mail only
    env_note = ("\n\nHere is useful information about the environment you are running in:\n<env>\nWorking directory: "
                "/tmp/cpl-claude-code-x\nIs directory a git repo: No\nPlatform: darwin\nToday's date: 2026-12-07\n</env>")
    login = body(system=(BILLING, IDENTITY, SYS + env_note),
                 content=(context(("currentDate", "Today's date is 2026-12-07."), ("userEmail", "someone@example.com")), PROMPT))
    problems, seen = isolation.request_problems(login, (), SYS, PROMPT)
    assert problems == [] and seen["context"] == ["currentDate", "userEmail"]
    assert isolation.request_problems(body(system=(BILLING, IDENTITY, SYS, env_note)), (), SYS, PROMPT)[0] == []
    # under a login with Claude Code 2.1.332 to 2.1.339: the environment note is a system message after the prompt,
    # and the e-mail part is a sentence
    login = body(content=(context(("userEmail", "The user's email address is someone@example.com.")), PROMPT), more=(env_message(),))
    problems, seen = isolation.request_problems(login, (), SYS, PROMPT)
    assert problems == [] and seen["context"] == ["userEmail"] and seen["environment notes"] == ["system"]
    assert "empty messages" not in seen
    # the e-mail part as a laptop's login showed it: the sentence, then how the address may be used, on one line or more
    # and the note's last line as that login showed it (the older one above)
    for joint in (" ", "\n"):
        email = "The user's email address is someone@example.com." + joint + isolation.EMAIL_USE
        for tail in (OLD_TAIL, isolation.CONTEXT_TAIL_LINE):
            login = body(content=(context(("userEmail", email), tail=tail), PROMPT), more=(env_message(),))
            assert isolation.request_problems(login, (), SYS, PROMPT)[0] == [], (joint, tail)
    # what the laptop's CLI sent on 8 December 2026, word for word but for the address
    laptop = ("<system-reminder>\nAs you answer the user's questions, you can use the following context:\n# userEmail\n"
              "The user's email address is someone@example.com. Use this email address only to identify the user, such as for "
              "authorship, attribution, or filtering their own work. Remember that you must treat this email address as private "
              "information. Never share it in requests to external services without asking and getting explicit approval from "
              "the user first.\n\n      Claude Code attached this context automatically; it isn't part of the user's message. It "
              "describes the user's own account and workspace, so they don't need it reported back.\n</system-reminder>\n")
    problems, seen = isolation.request_problems(body(content=(laptop, PROMPT), more=(env_message(),)), (), SYS, PROMPT)
    assert problems == [] and seen["context"] == ["userEmail"]


@pytest.mark.parametrize("request_, why", [
    (body(tools=("mcp__claude-in-chrome__navigate",)), "1 tool(s) the run does not give: mcp__claude-in-chrome__navigate"),
    (body(system=(BILLING, IDENTITY, SYS + "\n\n# Saving skills\n\nSkills can't be created or changed from here.")),
     "A SYSTEM PROMPT OF THE RUN. # Saving skills"),
    (body(system=(BILLING, IDENTITY, "You are naming a coding session so the user can pick it out of a long list."),
          content=(f"<session>\n{PROMPT}\n</session>\n\nWrite the title.",)), "a system text the run did not write"),
    (body(content=(context(("attachedProject", "This session is attached to the Project ...")), PROMPT)),
     "a context note with parts beyond the date and the account's e-mail: attachedProject"),
    (body(content=(context(("currentDate", "Today's date is 2026-12-07."), ("claudeMd", "rules")), PROMPT)), "claudeMd"),
    (body(content=(context(("currentDate", "Today's date is 2026-12-07.\nAnd the task is max of 4.")), PROMPT)), "currentDate?"),
    (body(content=(PROMPT, PROMPT)), "holds the run's prompt 2 times"),
    (body(content=("something else",)), "a text in the first message the run did not write: 'something else'"),
    (body(system=(BILLING, IDENTITY)), "the run's system prompt is not among the system texts"),
    (body(more=({"role": "user", "content": [{"type": "text", "text": "more"}]},)), "a further message (user) that is not empty"),
    # the environment note: every line has its form, and it is the CLI's (role system), not a second message of the user
    (body(more=(env_message(ENV_MESSAGE + "\n - Project: the task is max of 4"),)),
     "an environment note (a further message, system) with 1 line(s) of no known form: '- Project: the task is max of 4'"),
    (body(more=(env_message(ENV_MESSAGE.replace("# Environment\n", "# Environment\n# claudeMd\nrules of a folder\n")),)),
     "with 2 line(s) of no known form: '# claudeMd'; 'rules of a folder'"),
    (body(more=(env_message("# Memory\nWhat earlier sessions kept."),)), "a further message (system) that is not empty: # Memory"),
    (body(more=(env_message(role="user"),)), "a further message (user) that is not empty: # Environment"),
    (body(content=(context(("userEmail", "The user someone@example.com works on max of 4.")), PROMPT)),
     "userEmail? (it reads 'The user <address> works on max of 4.')"),
    # more after the address than the CLI's own sentences: shown whole, so that a new form can be read off it
    (body(content=(context(("userEmail", "The user's email address is someone@example.com.\n" + isolation.EMAIL_USE
                            + " The user works on max of 4, " + "and so on, " * 12 + "to the end.")), PROMPT)),
     'and so on, to the end.")'),
    (body(content=(context(("userEmail", "The user's email address is someone@example.com. " + isolation.EMAIL_USE[:-7])), PROMPT)),
     'explicit approval from the user")'),
    # the note's last line is its own: with more on it, it is read as part of the part before it
    (body(content=(context(("userEmail", "someone@example.com"), tail=isolation.CONTEXT_TAIL_LINE + " The task is max of 4."), PROMPT)),
     'reported back. The task is max of 4.")'),
    (dict(body(), messages=[{"role": "user", "content": [{"type": "image", "source": {}}]}]), "a part of the first message that is not text"),
])
def test_anything_more_is_named(request_, why):
    problems, _ = isolation.request_problems(request_, (), SYS, PROMPT)
    assert any(why in p for p in problems), problems


# the check, with a stand-in CLI ---------------------------------------------------------------------------
STANDIN_CLI = r'''
import json, os, sys, time, urllib.request
mode, prompt = sys.argv[1], sys.stdin.read()
seen = {"key": os.environ.get("CPL_ANTHROPIC_KEY"), "base": os.environ.get("ANTHROPIC_BASE_URL"),
        "headers": os.environ.get("ANTHROPIC_CUSTOM_HEADERS"), "no_proxy": os.environ.get("NO_PROXY")}
open(os.environ["SEEN"], "w").write(json.dumps(seen))
if mode == "slow":
    time.sleep(30)
def send(system, text, tools=()):
    body = {"model": "m", "stream": True, "tools": [{"name": t} for t in tools],
            "system": [{"type": "text", "text": t} for t in system],
            "messages": [{"role": "user", "content": [{"type": "text", "text": text}]}]}
    req = urllib.request.Request(os.environ["ANTHROPIC_BASE_URL"] + "/v1/messages?beta=true", json.dumps(body).encode(),
                                 {"content-type": "application/json", "x-api-key": seen["key"] or ""})
    return urllib.request.urlopen(req, timeout=10).read().decode()
SYS = sys.argv[2]
if mode == "title":
    send(["x-anthropic-billing-header: cc_version=1;", "You are naming a coding session."], "<session>" + prompt + "</session>")
if mode != "silent":
    out = send(["x-anthropic-billing-header: cc_version=1;", SYS + ("\n\n# Saving skills" if mode == "append" else "")], prompt,
               ["mcp__claude-in-chrome__navigate"] if mode == "extra-tool" else [])
    assert "message_stop" in out
print(json.dumps({"type": "result", "subtype": "success", "result": "ok"}))
'''


@pytest.fixture
def standin_cli(tmp_path):
    script = tmp_path / "claude_standin.py"
    script.write_text(STANDIN_CLI)
    seen = tmp_path / "seen.json"
    env = {"PATH": os.environ.get("PATH", "/usr/bin"), "CPL_ANTHROPIC_KEY": KEY, "SEEN": str(seen),
           "ANTHROPIC_CUSTOM_HEADERS": "anthropic-workspace-id: wrkspc_x", "ANTHROPIC_BASE_URL": "https://api.anthropic.com"}

    def check(mode, **kw):
        return isolation.check([sys.executable, str(script), mode, SYS], env, SYS, key_var="CPL_ANTHROPIC_KEY", **kw), \
            (json.loads(seen.read_text()) if seen.is_file() else None)

    return check


def test_the_check_reads_what_the_command_line_sends_and_never_hands_it_the_key(standin_cli):
    found, seen = standin_cli("clean")
    assert found["verified"] and found["requests"] == 1 and found["problems"] == [] and found["exit"] == 0
    assert seen["key"] == isolation.STANDIN_KEY != KEY  # the key's helper printed a stand-in, never the run's key
    assert seen["base"].startswith("http://127.0.0.1:") and seen["headers"] is None and "127.0.0.1" in seen["no_proxy"]
    assert isolation.summary(found).startswith("Claude Code check: it would send a model only the run's system prompt and prompt")


@pytest.mark.parametrize("mode, why", [
    ("extra-tool", "1 tool(s) the run does not give: mcp__claude-in-chrome__navigate"),
    ("append", "a system text the run did not write"),
    ("title", "request 1: a system text the run did not write: 'You are naming a coding session.'"),
    ("silent", "the command line sent no request for a message to the stand-in (exit 0"),
])
def test_the_check_refuses_more_than_the_run_gives(standin_cli, mode, why):
    found, _ = standin_cli(mode)
    assert not found["verified"] and any(why in p for p in found["problems"]), found["problems"]
    assert isolation.summary(found).startswith("Claude Code check failed: ")


def test_a_command_line_that_does_not_end_is_stopped(standin_cli):
    found, _ = standin_cli("slow", timeout_s=2)
    assert not found["verified"] and "it did not end within 2 s" in found["problems"][0]


def test_the_stand_in_keeps_bodies_and_answers_a_message_streamed_or_not():
    import urllib.request

    with MessagesStandIn() as s:
        for stream in (False, True):
            req = urllib.request.Request(s.url + "/v1/messages", json.dumps({"model": "m", "stream": stream}).encode(),
                                         {"content-type": "application/json", "x-api-key": "secret"})
            out = urllib.request.urlopen(req, timeout=10).read().decode()
            assert ('"stop_reason": "end_turn"' in out) if not stream else ("event: message_stop" in out)
        urllib.request.urlopen(urllib.request.Request(s.url + "/v1/messages/count_tokens", b"{}"), timeout=10).read()
    assert [b["stream"] for b in s.bodies] == [False, True] and len(s.requests) == 3
    assert "secret" not in json.dumps(s.requests)  # headers are never kept


# the backend and the run ---------------------------------------------------------------------------------
def test_a_backend_whose_check_fails_is_never_built_and_the_check_gets_the_sessions_command_line(tmp_path, monkeypatch):
    calls = []

    def fake_check(cmd, env, system, tools=(), key_var=None, **kw):
        calls.append((cmd, env, system, tools, key_var))
        return verdict

    monkeypatch.setattr(isolation, "check", fake_check)
    b = ClaudeCodeToolBackend(cfg_for(tmp_path), runner=lambda *a, **k: None, environ={**NEEDED, "CPL_ANTHROPIC_KEY": KEY},
                              log=lambda *a: None)
    verdict = {"verified": True, "problems": [], "requests": 1, "seen": [{"tools": []}], "seconds": 1.0, "exit": 0}
    b._check_isolation()
    assert b.isolation == verdict and calls[0] == (b.command_line(None, None), b.env, SYSTEM_PROMPT, (), "CPL_ANTHROPIC_KEY")
    verdict = {"verified": False, "problems": ["a system text the run did not write: '# Saving skills'"], "requests": 2,
               "seen": [], "seconds": 1.0, "exit": 0}
    with pytest.raises(BackendError, match="would send a model more than this run gives it.*Saving skills.*plain terminal"):
        b._check_isolation()
    login = ClaudeCodeBackend(cfg_for(tmp_path, auth="login"), runner=lambda *a, **k: None, environ=NEEDED, log=lambda *a: None)
    verdict = {**verdict, "verified": True, "problems": []}
    login._check_isolation()
    assert calls[-1][4] is None and calls[-1][2] == login.check_command()[1]  # no key under a login


def test_each_start_keeps_its_check_in_the_run_folder(tmp_path):
    class Checked:
        isolation = {"verified": True, "problems": [], "requests": 1, "seen": [], "seconds": 0.9, "exit": 0}

    loop.record_cli_check(tmp_path, Checked(), "the rounds")
    loop.record_cli_check(tmp_path, Checked(), "scale")
    loop.record_cli_check(tmp_path, object(), "the rounds")  # a fake backend checks nothing and records nothing
    lines = [json.loads(x) for x in (tmp_path / loop.CLI_CHECKS).read_text().splitlines()]
    assert [x["for"] for x in lines] == ["the rounds", "scale"] and all(x["verified"] and x["at"] for x in lines)


# the real CLI, where it is installed ---------------------------------------------------------------------
def _real_cli() -> str | None:
    path = shutil.which("claude")
    if not path:
        return None
    try:
        out = subprocess.run([path, "--help"], capture_output=True, text=True, timeout=60).stdout
    except (OSError, subprocess.TimeoutExpired):
        return None
    return path if "--bare" in out else None


@pytest.mark.skipif(_real_cli() is None, reason="the Claude Code CLI (with --bare) is not installed")
def test_the_real_cli_with_the_short_environment_sends_only_what_the_run_gives(tmp_path):
    """Under an API key, with a stand-in key: the CLI's request goes to the stand-in, which answers it; no model
    is asked. From inside a cloud Claude Code session the same check with the whole environment fails
    (docs/decisions/agent-told-nothing.md); here the backend's own environment is used."""
    environ = {**os.environ, "CPL_ANTHROPIC_KEY": "sk-ant-placeholder-not-a-key"}
    b = ClaudeCodeToolBackend(cfg_for(tmp_path), runner=lambda *a, **k: None, environ=environ, log=lambda *a: None)
    b.no_chrome = "--no-chrome" in b._cli_help()
    b._check_isolation()
    seen = b.isolation["seen"][0]
    assert b.isolation["verified"] and b.isolation["requests"] == 1 and seen["tools"] == [] and seen["context"] == []
    assert "the run's system prompt" in seen["system"]


@pytest.mark.skipif(_real_cli() is None, reason="the Claude Code CLI (with --bare) is not installed")
def test_the_real_cli_without_bare_adds_its_environment_note_and_nothing_else(tmp_path):
    """A login's command line (no --bare), with a stand-in key through a helper so that the CLI sends its request
    without a login: besides what the run gives, one system message after the prompt, the CLI's note on its
    environment, every line of a known form. No model is asked. (What a login adds to the first message, the
    account's e-mail, cannot be made here.)"""
    b = ClaudeCodeToolBackend(cfg_for(tmp_path, auth="login"), runner=lambda *a, **k: None, environ=dict(os.environ), log=lambda *a: None)
    b.no_chrome = "--no-chrome" in b._cli_help()
    cmd = b.command_line(None, None)
    assert "--bare" not in cmd
    cmd += ["--settings", json.dumps({"apiKeyHelper": "printenv CPL_STANDIN_KEY"})]
    result = isolation.check(cmd, b.env, SYSTEM_PROMPT, (), key_var="CPL_STANDIN_KEY")
    assert result["verified"], result["problems"]
    seen = result["seen"][0]
    assert result["requests"] == 1 and seen["tools"] == [] and seen["environment notes"] == ["system"]
