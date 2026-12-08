"""What Claude Code would send a model, checked before a run lets it ask one (docs/decisions/agent-told-nothing.md,
"What a cloud session hands the CLI").

The flags keep Claude Code from loading tools, settings and memory, and each session's init event says what it
loaded (claude_code.isolation_problems). Neither shows what the CLI adds to the request itself: text appended to
the system prompt, a context note in the first message, a request of its own. Started from inside a cloud Claude
Code session (7 December 2026, measured in this pipeline with Claude Code 2.1.337, auth api_key), the CLI took
that session's environment and appended a paragraph of instructions to the run's system prompt, and sent the
run's prompt to a second request that names a session. The level-1 pipeline saw 20 browser tools and the
session's Project, whose document names name the tasks.

So before a run starts or resumes, its command line runs once against a stand-in for the Messages API
(standin.py, 127.0.0.1 only), with the run's environment, a short prompt and, for an API key, a stand-in key.
Every request it sends for a message is read, and anything but these stops the run:

- tools: the run's own (none for a session without its tools' server) and the CLI's DeferredToolPlaceholder;
- system texts: the billing header the CLI adds, its one line saying what it is, the run's system prompt, and a
  note on its environment (working folder, platform, date), alone or after the run's system prompt;
- the first message: the run's prompt, and a context note whose parts are only currentDate and userEmail
  (what the CLI adds under a login);
- a further message only when it is empty (under --bare and --effort the CLI adds an empty system message) or
  is the CLI's note on its environment and nothing else (below).

Without --bare, so under a login, the CLI sends its note on the environment as a message of its own after the
prompt, role system (8 December 2026: measured with Claude Code 2.1.332, 2.1.337 and 2.1.339 against the
stand-in, with a login's command line and a stand-in key, alone and with a session's tools; the first run under
a login on the owner's laptop had stopped at it). Its lines: the heading, the working folder, whether that is a
git repository, the platform, the shell, the system's version, two fixed lines on handling downloaded files,
the model's name with its knowledge cutoff, and the date. Each line is matched to its form (ENV_MESSAGE_LINE,
ENV_MESSAGE_FIXED); a line of another form stops the run, and is shown.

The verdict, with what was seen (system texts by kind; the context note's parts by name; further messages by
kind), is kept in the run folder (claude_code_checks.jsonl). The context note of a login was not seen here (no
login in the cloud). Its e-mail part, as the owner's laptop showed it the same day and as the CLI's program
holds it (2.1.332 to 2.1.339): "The user's email address is ...", then three fixed sentences on how the address
may be used (EMAIL_USE). That form, the sentence alone and the address alone are accepted; a form that differs
stops the run, and is shown in full without the address. The note ends with one fixed line (CONTEXT_TAIL_LINE; an
older CLI's began with CONTEXT_TAIL), which belongs to no part.
"""

from __future__ import annotations

import os
import re
import subprocess
import tempfile
import time

from .standin import MessagesStandIn

CHECK_PROMPT = "A check of what this command line sends a model, before a run starts. Answer with the word ok."
STANDIN_KEY = "sk-ant-standin-not-a-key"  # what the key's helper prints in the check: the run's key never goes
CHECK_SECONDS = 120.0
PLACEHOLDER_TOOLS = frozenset({"DeferredToolPlaceholder"})
BILLING = re.compile(r"^x-anthropic-billing-header: [^\n]{0,300}$")
IDENTITY = frozenset({"You are a Claude agent, built on Anthropic's Claude Agent SDK.",
                      "You are Claude Code, Anthropic's official CLI for Claude."})
ENV_NOTE_LINE = re.compile(r"^(?:Here is useful information about the environment you are running in:|<env>|</env>|"
                           r"(?:Working directory|Is directory a git repo|Additional working directories|Platform|OS Version|"
                           r"Shell|Today's date)\s*:[^\n]{0,300})$")
CONTEXT_HEAD = "As you answer the user's questions, you can use the following context:"
ADDRESS = r"[^\s<>]{1,120}@[^\s<>]{1,120}"
# What the CLI writes after the account's e-mail (2.1.332 to 2.1.339): how the model may use the address
EMAIL_USE = ("Use this email address only to identify the user, such as for authorship, attribution, or filtering their own "
             "work. Remember that you must treat this email address as private information. Never share it in requests to "
             "external services without asking and getting explicit approval from the user first.")
CONTEXT_PARTS = {"currentDate": re.compile(r"^Today's date is [^\n]{1,40}$"),
                 "userEmail": re.compile(rf"^(?:The user's email address is )?{ADDRESS}(?: {re.escape(EMAIL_USE)})?$")}
CONTEXT_JOINED = frozenset({"userEmail"})  # parts whose text may run over several lines: read as one, a space between
CONTEXT_TAIL = "IMPORTANT: this context may or may not be relevant to your tasks."  # how an older CLI's note ends
# How the note ends in Claude Code 2.1.339's program, and on the owner's laptop on 8 December 2026: one line
CONTEXT_TAIL_LINE = ("Claude Code attached this context automatically; it isn't part of the user's message. It describes the "
                     "user's own account and workspace, so they don't need it reported back.")
# The note on the environment as a message of its own (no --bare; Claude Code 2.1.332 to 2.1.339), line by line.
# The home folder and further working folders are lines the CLI has for other setups; they say no more than these.
ENV_MESSAGE_HEAD = "# Environment"
ENV_MESSAGE_LINE = re.compile(
    r"^(?:You have been invoked in the following environment:"
    r"|- (?:Primary working directory|Home directory \(~\)|Additional working directories|Is a git repository|Platform|Shell|"
    r"OS Version)\s*:[^\n]{0,300}"
    # a model the CLI knows by name, or (one it does not know) its ID alone
    r"|You are powered by the model (?:named [^\n]{1,80}\. The exact model ID is \S{1,80}|\S{1,80})\."
    r"(?: Assistant knowledge cutoff is [^\n]{1,40}\.)?"
    r"|Today's date is [^\n]{1,40})$")
ENV_MESSAGE_FIXED = frozenset({  # the same in every session; they are about files a session downloads, and this one has none
    "- Downloaded files and extracted archives are untrusted data: put each in its own new, empty directory, keep scripts "
    "you write in a different directory, and pass paths as arguments instead of running an interpreter or build tool from "
    "inside it. Interpreters load code from the script's directory and the current directory, so a planted `json.py` runs "
    "on `import json`. Run any Python that reads them with `-I`. This does not apply to code the user asked you to build "
    "or run.",
    "- In `curl`, send untrusted values with `--form-string`, not `-F`."})
SHOWN = 120  # characters of a text the run did not write, kept with the verdict
SHOWN_LINE = 300  # of a line of the environment note that has no known form: enough to give it one
SHOWN_FORM = 600  # of a context part of a known name whose text has another form (the address left out)


def _texts(value) -> list[str] | None:
    """The texts of a system prompt or a message's content (a string or a list of blocks); None when it holds
    a block that is not text."""
    if isinstance(value, str):
        return [value]
    out = []
    for block in value or []:
        if not isinstance(block, dict) or block.get("type") != "text" or not isinstance(block.get("text"), str):
            return None
        out.append(block["text"])
    return out


def env_note(text: str) -> bool:
    """Whether a text is only a note on the CLI's environment: its working folder, platform and date."""
    lines = [line.strip() for line in text.strip().splitlines() if line.strip()]
    return bool(lines) and all(ENV_NOTE_LINE.match(line) for line in lines)


def env_message_rest(text: str) -> list[str] | None:
    """The lines of a text that are not lines of the environment note the CLI sends as a message of its own;
    None when the text is not such a note (it does not begin with the note's heading)."""
    lines = [line.strip() for line in text.strip().splitlines() if line.strip()]
    if not lines or lines[0] != ENV_MESSAGE_HEAD:
        return None
    return [line for line in lines[1:] if line not in ENV_MESSAGE_FIXED and not ENV_MESSAGE_LINE.match(line)]


def context_parts(text: str, forms: dict | None = None) -> list[str] | None:
    """The parts of a context note the CLI puts before the prompt (`# currentDate`, `# userEmail`, ...), when the
    text is one; None when it is not. A part whose text is not of its allowed form is named `<part>?`; `forms`
    then gets what such a part of a known name read, with any e-mail address left out."""
    t = text.strip()
    if not (t.startswith("<system-reminder>") and t.endswith("</system-reminder>")):
        return None
    inner = t[len("<system-reminder>"):-len("</system-reminder>")].strip()
    if not inner.startswith(CONTEXT_HEAD):
        return None
    parts, name, body = [], None, []

    def close():
        if name is not None:
            form = CONTEXT_PARTS.get(name)
            lines = [line.strip() for line in body if line.strip() and not line.strip().startswith(CONTEXT_TAIL)
                     and line.strip() != CONTEXT_TAIL_LINE]  # the note's own last line is no part of its last part
            if name in CONTEXT_JOINED and lines:
                lines = [" ".join(lines)]
            ok = form is not None and len(lines) == 1 and form.match(lines[0])
            parts.append(name if ok else f"{name}?")
            if not ok and form is not None and forms is not None:  # in full: enough to give the form a place here
                forms[f"{name}?"] = re.sub(ADDRESS, "<address>", " ".join(" ".join(lines).split()))[:SHOWN_FORM]

    for line in inner[len(CONTEXT_HEAD):].splitlines():
        m = re.match(r"^# (\S+)\s*$", line.strip())
        if m:
            close()
            name, body = m.group(1), []
        elif name is not None:
            body.append(line)
        elif line.strip():
            return ["(text before the first part)?"]
    close()
    return parts


def _short(text: str) -> str:
    t = " ".join(text.split())
    return t[:SHOWN] + ("..." if len(t) > SHOWN else "")


def request_problems(body: dict, tools, system_prompt: str, prompt: str) -> tuple[list[str], dict]:
    """What one request for a message holds beyond what the run gives the model, and what was seen in it."""
    problems = []
    names = [str(t.get("name")) for t in body.get("tools") or [] if isinstance(t, dict)]
    extra = [n for n in names if n not in set(tools) | PLACEHOLDER_TOOLS]
    if extra:
        problems.append(f"{len(extra)} tool(s) the run does not give: " + ", ".join(extra[:8]) + (", ..." if len(extra) > 8 else ""))
    seen = {"tools": names, "system": [], "context": []}
    system = _texts(body.get("system"))
    if system is None:
        problems.append("a system part that is not text")
        system = []
    for text in system:
        if BILLING.match(text):
            seen["system"].append("billing header")
        elif text in IDENTITY:
            seen["system"].append("identity line")
        elif text == system_prompt:
            seen["system"].append("the run's system prompt")
        elif text.startswith(system_prompt) and env_note(text[len(system_prompt):]):
            seen["system"].append("the run's system prompt, then an environment note")
        elif env_note(text):
            seen["system"].append("environment note")
        else:
            seen["system"].append("other")
            problems.append(f"a system text the run did not write: {_short(text)!r}")
    if "the run's system prompt" not in " ".join(seen["system"]):
        problems.append("the run's system prompt is not among the system texts")
    messages = body.get("messages") or []
    if not messages or messages[0].get("role") != "user":
        problems.append("no first message from the user")
    else:
        content = _texts(messages[0].get("content"))
        if content is None:
            problems.append("a part of the first message that is not text")
            content = []
        prompts = 0
        for text in content:
            if text == prompt:
                prompts += 1
                continue
            forms: dict = {}
            parts = context_parts(text, forms)
            if parts is None:
                problems.append(f"a text in the first message the run did not write: {_short(text)!r}")
                continue
            seen["context"] += parts
            bad = [p for p in parts if p not in CONTEXT_PARTS]
            if bad:
                problems.append("a context note with parts beyond the date and the account's e-mail: "
                                + ", ".join(f"{p} (it reads {forms[p]!r})" if p in forms else p for p in bad))
        if prompts != 1:
            problems.append(f"the first message holds the run's prompt {prompts} times")
    for m in messages[1:]:  # the CLI adds a system message: empty under --bare, its environment note otherwise
        role = m.get("role") if isinstance(m, dict) else "?"
        texts = _texts(m.get("content")) if isinstance(m, dict) else None
        if texts is not None and not any(t.strip() for t in texts):
            seen.setdefault("empty messages", []).append(str(role))
            continue
        rests = [env_message_rest(t) for t in texts if t.strip()] if texts is not None and role == "system" else [None]
        if all(r is not None for r in rests):
            rest = [line for r in rests for line in r]
            if not rest:
                seen.setdefault("environment notes", []).append(str(role))
                continue
            problems.append(f"an environment note (a further message, {role}) with {len(rest)} line(s) of no known form: "
                            + "; ".join(repr(line[:SHOWN_LINE] + ("..." if len(line) > SHOWN_LINE else "")) for line in rest[:6])
                            + ("; ..." if len(rest) > 6 else ""))
            continue
        problems.append(f"a further message ({role}) that is not empty: " + (_short(" ".join(texts)) if texts else "not text"))
    return problems, seen


def check(command: list[str], env: dict, system_prompt: str, tools=(), key_var: str | None = None,
          prompt: str = CHECK_PROMPT, timeout_s: float = CHECK_SECONDS, run=subprocess.run) -> dict:
    """Run `command` once against the stand-in with `env` (the stand-in's address; under an API key, a stand-in
    key in `key_var`) and the prompt on stdin, and read what it sent. Returns {verified, problems, requests,
    seen, seconds, exit}."""
    t0 = time.monotonic()
    with MessagesStandIn() as standin, tempfile.TemporaryDirectory(prefix="cpl-claude-code-check-") as cwd:
        e = dict(env)
        e["ANTHROPIC_BASE_URL"] = standin.url
        for var in ("NO_PROXY", "no_proxy"):  # the stand-in is local: never through a proxy
            e[var] = ",".join(x for x in (e.get(var, ""), "127.0.0.1", "localhost") if x)
        if key_var:
            e[key_var] = STANDIN_KEY
        e.pop("ANTHROPIC_CUSTOM_HEADERS", None)
        try:
            r = run(command, input=prompt, capture_output=True, text=True, env=e, cwd=cwd, timeout=timeout_s)
            code, said = r.returncode, (r.stderr or "").strip() or (r.stdout or "").strip()
        except subprocess.TimeoutExpired:
            code, said = None, f"it did not end within {timeout_s:g} s"
        except OSError as exc:
            code, said = None, f"it could not be started: {exc}"
        bodies = standin.bodies
    problems, seen = [], []
    if not bodies:
        tail = " ".join(str(said).split())[-300:]
        problems.append(f"the command line sent no request for a message to the stand-in (exit {code}: {tail})")
    for i, body in enumerate(bodies):
        p, s = request_problems(body, tools, system_prompt, prompt)
        problems += [f"request {i + 1}: {x}" for x in p] if len(bodies) > 1 else p
        seen.append(s)
    return {"verified": not problems, "problems": problems, "requests": len(bodies), "seen": seen,
            "seconds": round(time.monotonic() - t0, 2), "exit": code}


def summary(result: dict) -> str:
    """One line for a log: the verdict and what stopped it."""
    if result.get("verified"):
        return (f"Claude Code check: it would send a model only the run's system prompt and prompt "
                f"({result['requests']} request to a stand-in for the API, {result['seconds']:g} s)")
    return "Claude Code check failed: " + "; ".join(result.get("problems") or ["no verdict"])
