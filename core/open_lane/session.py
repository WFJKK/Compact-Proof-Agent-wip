"""One open-lane session: the agent's workspace, its five tools (seven in a python_then_lean proof round), their
budgets and their log.

A session lives in an attempt's folder:

    attempt_j/open_lane/
        session.json          what the tools need (paths, networks, budgets) and what was used so far
        tools.jsonl           every tool call, appended as it happens: tool, arguments, outcome, seconds
        workspace/            the agent's Lean modules (Candidate/<Name>.lean) and their compiled output
        submissions/<n>/      one folder per submit_candidate call: the candidate as submitted, receipt.json

The tools:

- lean_check(path, source or edits, network, claimed_count, certificate, checker, plan): save a module in the
  workspace (its full source, or edits to the module saved at that path, each of whose old texts must occur
  exactly once) and compile it against the protected modules of that network and claim (`accept.py compile` of
  the Lean project, in its box), returning the compiler's messages; with `checker`, also the scoring preview
  (the counted-language closure, the description size against the budget and the last-bits test); with `plan`, the claim's protected
  module has that plan, for a planned checker. Counts against the compile budget.
- run_python(code, network): run code in the recipe sandbox with that network's weights and info, returning
  what it printed. Same limits as a recipe.
- search_library(query, max_results): search the files of the Lean project that the run shows the agent (its
  surface, core.open_lane.surface: in the minimal-knowledge condition the specification, the network's
  semantics and the counted language; no docs, none of the fixed rules' sources).
- read_file(path, start, lines): read a stretch of one of those files, or of a module of the workspace, numbered.
- submit_candidate(network, claimed_count, theorem, modules, scored, kind): hand the workspace's modules to
  the acceptance service (`accept.py submit`); returns the receipt. The workspace modules that the listed
  ones import (transitively) are added. Counts against the submission budget.

The service is the Lean project's; this file is its client and never decides anything about a proof.

Carried modules: a new session's workspace starts with the modules of every submission the service accepted
in the run's earlier rounds (the latest accepted version of each module), compiled there before the agent
begins, through the same `accept.py compile` as lean_check and without charge to the budgets. The agent
imports them instead of pasting their code again; whatever it submits is compiled and checked afresh by the
service, as every submission is. session.json's `carried` says what was carried, whether it compiled and how long
that took. In a run that continues an earlier one (core.open_lane.continuation), the earlier run's accepted
modules come first, round 1 starts from that run's last session (its drafts and Python files), and each entry
names the run (`from_run`).

Replaced carried modules (open_lane.carried_replace): when the Lean library has changed since a module was
accepted, the person running the run may give a version adapted to it. The workspace then gets that file in
place of the carried one, wherever the carried one is still the version the replacement was made for (its
sha256); a later accepted version of the path is carried as it is. The entry's `replaced` says so, with both
digests and the note shown to the agent. core.open_lane.dry_start shows, before a run, whether the carried
modules compile and how long they take.

Drafts: the agent's unfinished work goes on with it. A new session of a proof round also gets the modules
that the workspace of the latest earlier round's session held when that session ended and that are not the
version a carried module has (draft_modules): at their own path, or set apart in drafts/ (drafts/Candidate/...,
which read_file reads) when a carried module holds the path. They are not accepted and are listed apart from
the carried modules; they are never compiled before the agent begins, and a submission of them is checked as
any other. session.json's `drafts` says what was put where, when each was last saved and whether it compiled
then. A draft the agent leaves as it was goes on to the next round the same way.

The Python workspace: py/ in the session folder. Each run_python call starts in a fresh folder, with the
workspace's files at py/ (importable: `import name` loads py/name.py); what the call leaves there is the
workspace afterwards, within open_lane.python_workspace_mb and python_workspace_files (a link, a file with a
second name or an odd name is not kept). save_as keeps the call's code itself as py/<name>.py before it
runs. read_file reads its text files. A new session of a proof round starts with the workspace the latest
earlier round's session ended with (python_workspace_from); session.json's `py_files` says when each file
was last saved. Nothing in it is checked or counted: it is the agent's notebook.

Budgets persist in session.json, so a session that is started again (a resumed run) continues them rather
than starting afresh, and its earlier submissions and their receipts stay.

The session's clock: the backend starts it before each run of the agent (start_clock), for as long as that run
may last (open_lane.worker_seconds), and its last open_lane.notes_reserve_seconds are kept for the agent's
answer, which holds its notes for the next round. Every tool's answer says how many seconds are left before
them (`remaining.seconds`). No call starts when none are left, and none runs past them: a compile, a program
or a submission still running then is stopped, with every process it started, and the agent is told so. What
the agent wrote is saved before a call starts (a module before it is compiled, run_python's code before it
runs, as python/<n>.py), so a call or a session that is stopped loses nothing of it.

A proof round of a python_then_lean run (core.open_lane.workflow) records its phase (discovery or
formalization) in session.json's `workflow` and offers RESEARCH_TOOLS: the five, research_write and
research_list on the run's research folder (core.open_lane.research), run_python with declared input and output
files and an experiment record per call (experiments/<call>/), and, in discovery, Lean calls that name a
candidate and a question and draw on the phase's Lean allowance. A submission's candidate is written beside its
manifest (research.json), never into it.

A run whose checker the service runs compiled (open_lane.instance compiled; the Lean service's scored.run):
its sessions' proofs have no instance theorem and claim no count. lean_check takes no claimed count and
compiles against the network's own protected module; with `checker` its preview holds the run (`run`: the
count, the bill and the length a submission gets). submit_candidate takes a checker with its soundness
theorem (`scored`: checker, sound, certificate, plan), to which the session adds `run: compiled`, or a lemma;
a scored block with an instance or a bill is refused here, before a submission is spent on it. session.json's
`instance` says so, and the tools' texts are the ones of that mode (tool_table).

Start drafts (open_lane.start_drafts): the first session of a fresh run gets the modules the person running
it gives it, as drafts: listed apart in the prompt with the person's note, never compiled before the agent
begins, never accepted until a submission of them is.

A session after the proof rounds (core.open_lane.stages) works under a lock (core.open_lane.lock): the
locked proof's checker modules are in its workspace, cannot be saved over, and are written again from the
lock before every compile and submission. When the service accepts a scored proof of the seed check, or a
lemma of the scaling question, Lean is asked whether the modules the service compiled hold the locked
checker; the answer goes into the submission's lock.json and to the agent (`locked_checker`). That is a
question about which checker a proof has, never about whether the proof is valid: that stays the service's.

In a run whose surface names the Lean project's library, Lean is also asked, of every module that compiled
and of every accepted submission, whether its constants mention a constant of that library which the run does
not show (core.open_lane.offered). The answer goes to the agent (`offered`) and, for a submission, into its
offered.json; a proof that does is recorded without a length (core.open_lane.records). What the compiler
prints is not filtered, and the agent can ask Lean about any constant: a compile whose output matches an
expression the surface forbids is marked in the log (`showed`), for whoever reviews the run.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

import psutil

from ..runner import WORKSPACE as PY_DIR
from ..runner import Limits, run_recipe, workspace_files
from ..sandbox import Sandbox
from ..util import REPO_ROOT
from . import continuation
from . import offered
from . import research
from . import libraries
from . import neutral
from . import record
from . import surface as surfaces
from . import workflow

MAX_TEXT = 20000  # characters of compiler output, program output or search results returned to the agent


def error_lines(text: str, limit: int = 20) -> list[str]:
    """The compiler's error lines (the message head only, cut to a line), for the tool log: the log keeps
    the first 500 characters of a compile's output, which in pilot 2 were warnings that hid the errors."""
    out = []
    for line in text.splitlines():
        if ": error" in line or line.startswith("error"):
            out.append(line[:300])
            if len(out) >= limit:
                break
    return out


def shorten_paths(text: str, run_dir) -> str:
    """A text for the agent with this machine's paths made short: a module the service compiled (in a session's
    workspace or a submission's folder) by its path in Candidate/, anything else in the run's folder as <run>/,
    the home folder as ~. Lean names a file by its absolute path, which names the run and the machine's user:
    nothing the agent needs, and a run named for a pilot would match the surface's forbidden list in every
    message Lean prints."""
    if not text:
        return text
    run = str(Path(run_dir))
    text = re.sub(re.escape(run) + r"/round_\d+/attempt_\d+/open_lane/(?:workspace|submissions/\d+)/", "", text)
    text = text.replace(run + "/", "<run>/")
    home = str(Path.home())
    if home not in ("", "/"):
        text = text.replace(home + "/", "~/")
    return text


def excerpt(text: str, limit: int = MAX_TEXT) -> str:
    """Compiler output cut to the limit: the first errors and the last lines (one later error, a `decide`
    that cannot reduce, can be thousands of lines, and the first error is the one to fix)."""
    if len(text) <= limit:
        return text
    head, tail = limit * 3 // 4, limit // 4
    return text[:head] + "\n[...]\n" + text[-tail:]
MAX_SOURCE = 400_000  # characters of one module
MODULE_PATH = re.compile(r"^Candidate/([A-Za-z_][A-Za-z0-9_]*/)*[A-Za-z_][A-Za-z0-9_]*\.lean$")
CHECKER_NAME = re.compile(r"^Candidate(\.[A-Za-z_][A-Za-z0-9_]*)+$")  # as the service checks a manifest's names
SCORING_PREVIEW_NOTE = ("What scoring checks without the kernel, measured as the score step measures it: whether the "
                        "checker uses only the counted language, its description size against the budget, and the "
                        "last-bits test (`last_bits`: what the compiled checker certifies on the network, with its bill, "
                        "and on copies of the network whose weights differ in their last bits). Not a "
                        "verdict: a submission's score step also has the kernel check the soundness and instance theorems "
                        "and time the general layer.")
SCORING_PREVIEW_NOTE_COMPILED = ("What a submission of this checker gets, measured as the service measures it: whether the "
                                 "checker uses only the counted language, its description size against the budget, the run "
                                 "(`run`: the count the compiled checker certifies on the network with this call's "
                                 "certificate and plan, its bill, and the length they make) and the last-bits test "
                                 "(`last_bits`: the count on copies of the network whose weights differ in their last "
                                 "bits). Not a verdict: a submission also has the kernel check the soundness theorem and "
                                 "time it, and only then is the count a proved one.")
PY_MODULE = re.compile(r"^py/[A-Za-z_][A-Za-z0-9_]*\.py$")  # run_python's save_as
MIB = 1024 * 1024  # not a size: bytes in a mebibyte
SUBMIT_TIMEOUT_S = 4 * 3600
COMPILE_TIMEOUT_S = 3600  # the most one lean_check may be given (its max_seconds)
COMPILE_SECONDS = 600  # one lean_check's limit unless the call asks for more (open_lane.compile_seconds)
EARLY_WORD_TIMEOUT_S = 180  # for Lean's word, at a compile, on what a module uses of the library; asked again at a submission
LATE_QUESTION_S = 20  # with fewer seconds left after a compile or a submission, Lean's further questions wait for the session's end
TIME_UP = ("this session's time is up: its last {reserve:.0f} s are kept for your answer. Call no more tools; end now with "
           "the answer the message asks for, in its format.")


def _monotonic() -> float:  # the clocks of a session's deadline, apart so that a test can move them
    return time.monotonic()


def _wall() -> float:
    return time.time()


def kill_tree(pid: int) -> None:
    """Kill a process and every process under it. subprocess kills only the process it started, and a compile
    runs in a grandchild of the service's process (the box's runner, which becomes Lean): stopping the service
    alone would leave Lean running beside whatever comes next."""
    try:
        root = psutil.Process(pid)
        procs = root.children(recursive=True) + [root]
    except psutil.Error:
        return
    for p in procs:
        try:
            p.kill()
        except psutil.Error:
            pass
    psutil.wait_procs(procs, timeout=10)
ROUND_DIR = re.compile(r"^round_(\d+)$")


class ToolError(ValueError):
    """A tool refused the call: the message goes back to the agent."""


# The imports at the head of a module, read as the service reads them: blank lines and `--` comments are skipped,
# and the first other line ends the imports (one reading for the session and the libraries' own checks).
module_imports = libraries.module_imports


def module_name(rel: str) -> str:
    """Candidate/A/B.lean -> Candidate.A.B"""
    return rel[: -len(".lean")].replace("/", ".")


def module_rel(name: str) -> str:
    """Candidate.A.B -> Candidate/A/B.lean"""
    return name.replace(".", "/") + ".lean"


def _accepted_into(latest: dict[str, dict], base: Path, rounds, from_run: str | None) -> None:
    """The modules of the submissions the service accepted in those rounds of the run folder at base (a run's,
    or its copy of an earlier run's), each over any earlier version of its path."""
    for kk in rounds:
        rdir = Path(base) / f"round_{kk:03d}"
        attempts = sorted((p for p in rdir.glob("attempt_*") if p.name[len("attempt_"):].isdigit()),
                          key=lambda p: int(p.name[len("attempt_"):]))
        for adir in attempts:
            sub = adir / "open_lane" / "submissions"
            if not sub.is_dir():
                continue
            for d in sorted(p for p in sub.iterdir() if p.is_dir() and p.name.isdigit()):
                try:
                    receipt = json.loads((d / "receipt.json").read_text())
                    manifest = json.loads((d / "manifest.json").read_text())
                except (OSError, ValueError):
                    continue
                if receipt.get("status") != "accepted":
                    continue
                kept = offered.read(d)  # in a run that holds proofs to its surface: is this one clean?
                for rel in manifest.get("modules") or []:
                    f = d / rel
                    if not isinstance(rel, str) or not MODULE_PATH.match(rel) or f.is_symlink() or not f.is_file():
                        continue
                    latest[rel] = {
                        "beyond_offered": bool(kept) and kept.get("clean") is False,
                        "path": rel, "source": str(f), "round": kk, "attempt": int(adir.name[len("attempt_"):]),
                        "submission": int(d.name), "kind": manifest.get("kind", "performance"),
                        # a proof whose checker the service ran names no theorem but its soundness theorem
                        "theorem": manifest.get("theorem") or (manifest.get("scored") or {}).get("sound"),
                        "statement": receipt.get("statement"),
                        "scored": (receipt.get("scoring") or {}).get("status") == "scored",
                        "certified": receipt.get("certified_count"), "length": (receipt.get("scoring") or {}).get("length"),
                        "network": manifest.get("network"), "claimed_count": int(manifest.get("claimed_count") or 0),
                        "certificate": (manifest.get("scored") or {}).get("certificate") or None,
                        **({"claim": "wrong"} if receipt.get("claim") == "wrong" else {}),  # a proof of wrong inputs
                        **({"from_run": from_run} if from_run else {}),
                    }


def carried_modules(run_path: Path, k: int) -> list[dict]:
    """The modules of the submissions the service accepted in rounds 1 to k - 1 of the run, and, in a run that
    continues an earlier one (core.open_lane.continuation), in that run's proof rounds before them: the latest
    accepted version of each module path (by run, round, attempt and submission), in an order where every
    module comes after the carried modules it imports. Each entry names the submission it comes from (and the
    earlier run, `from_run`) and what that submission proved; `source` is the submitted file."""
    latest: dict[str, dict] = {}
    for base in continuation.roots(Path(run_path)):  # the earlier runs this one goes on from, oldest first
        _accepted_into(latest, base, continuation.rounds_of(base), continuation.run_id_of(base))
    _accepted_into(latest, Path(run_path), range(1, k), None)
    names = {module_name(rel): rel for rel in latest}
    deps = {n: [i for i in module_imports(Path(latest[rel]["source"]).read_text()) if i in names] for n, rel in names.items()}
    order: list[str] = []
    state: dict[str, int] = {}

    def visit(n: str) -> None:
        if state.get(n):  # done, or on the current path (a cycle, which the compiler will report)
            return
        state[n] = 1
        for dep in deps[n]:
            visit(dep)
        state[n] = 2
        order.append(n)

    for n in sorted(names):
        visit(n)
    return [latest[names[n]] for n in order]


def last_compiles(session_path: Path) -> dict[str, dict]:
    """Per module path, the outcome of the last lean_check of a session that saved it (tools.jsonl): a refused
    call saves nothing, so this is the call that saved the text the workspace holds."""
    out: dict[str, dict] = {}
    log = Path(session_path) / "tools.jsonl"
    if not log.is_file():
        return out
    for line in log.read_text().splitlines():
        try:
            e = json.loads(line)
        except ValueError:
            continue
        outcome, path = e.get("outcome") or {}, (e.get("args") or {}).get("path")
        if e.get("tool") == "lean_check" and "ok" in outcome and isinstance(path, str):
            out[path] = outcome
    return out


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()[:16]


def source_session(run_path: Path, k: int) -> tuple[Path | None, int | None]:
    """The session whose unfinished work a new session of proof round k starts from: the latest earlier round's
    (its last attempt), with that round's number; in round 1 of a run that continues an earlier one, the last
    session of the copy of that run (continuation.origin names the run); (None, None) otherwise."""
    def last_session(base: Path, rounds) -> tuple[Path | None, int | None]:
        for kk in rounds:
            attempts = sorted((p for p in (Path(base) / f"round_{kk:03d}").glob("attempt_*")
                               if p.name[len("attempt_"):].isdigit() and (p / "open_lane" / "workspace").is_dir()),
                              key=lambda p: int(p.name[len("attempt_"):]))
            if attempts:
                return attempts[-1] / "open_lane", kk
        return None, None

    found = last_session(Path(run_path), range(k - 1, 0, -1))
    for base in reversed(continuation.roots(Path(run_path))):
        if found[0] is not None:
            break
        found = last_session(base, sorted(continuation.rounds_of(base), reverse=True))
    return found


def python_workspace_from(run_path: Path, k: int) -> list[dict]:
    """The Python workspace a new session of proof round k starts with: the files of py/ of the session of
    source_session as it ended, each with the round it was last saved in (None when that is not on record)."""
    src, _ = source_session(run_path, k)
    if src is None:
        return []
    try:
        before = json.loads((src / "session.json").read_text()).get("py_files") or {}
    except (OSError, ValueError, AttributeError):
        before = {}
    before = before if isinstance(before, dict) else {}
    earlier = continuation.origin(src, Path(run_path))  # a session of an earlier run this one continues
    files, _ = workspace_files(src / PY_DIR)
    out = []
    for rel, path in sorted(files.items()):
        data = path.read_bytes()
        meta = before.get(rel) if isinstance(before.get(rel), dict) else {}
        same = meta.get("sha256") == _sha(data)
        from_run = (meta.get("from_run") if same else None) or earlier
        out.append({"path": rel, "data": data, "bytes": len(data), "sha256": _sha(data),
                    "saved_round": meta.get("saved_round") if same else None, **({"from_run": from_run} if from_run else {})})
    return out


def draft_modules(run_path: Path, k: int, carried: list[dict]) -> list[dict]:
    """The agent's unfinished modules for a new session of proof round k, from the session of the latest earlier
    round (its last attempt) as it ended: each module of its workspace whose text is not the version a module
    carried into round k has, and each draft it had set apart and left as it was (its workspace still holding,
    at that path, what it held when the draft was set apart). A draft goes to its own path, or to drafts/ when a
    carried module holds the path. Each entry: path, text, set_apart, lines, sha256, the round its text was last
    saved in and whether it compiled then (None when no compile of it is on record)."""
    src, kk = source_session(run_path, k)
    if src is None:
        return []
    held = {m["path"]: Path(m["source"]).read_bytes() for m in carried}
    try:
        state = json.loads((src / "session.json").read_text())
        before = {d["path"]: d for d in state.get("drafts") or []
                  if isinstance(d, dict) and isinstance(d.get("path"), str)}
        # a carried module that session held in a replaced version (open_lane.carried_replace): still the carried one
        swapped = {m["path"]: m["replaced"].get("sha256") for m in state.get("carried") or []
                   if isinstance(m, dict) and isinstance(m.get("replaced"), dict)}
    except (OSError, ValueError, AttributeError):
        before, swapped = {}, {}
    saved = last_compiles(src)
    earlier = continuation.origin(src, Path(run_path))  # a session of an earlier run this one continues
    here_from = {"from_run": earlier} if earlier else {}
    kept = ("saved_round", "compiled", "stopped", "from_run", "given", "note")
    found: dict[str, tuple[bytes, dict]] = {}
    ws = src / "workspace"
    for f in sorted(ws.glob("Candidate/**/*.lean")):
        rel = f.relative_to(ws).as_posix()
        if f.is_symlink() or not f.is_file() or not MODULE_PATH.match(rel):
            continue
        data = f.read_bytes()
        prior = before.get(rel) or {}
        if rel in saved:  # saved in that session
            meta = {"saved_round": kk, "compiled": saved[rel].get("ok"), "stopped": bool(saved[rel].get("timed_out")), **here_from}
        elif not prior.get("set_apart") and prior.get("sha256") == _sha(data):  # a draft it was given and left as it was
            meta = {k2: prior.get(k2) for k2 in kept if k2 in prior or k2 not in ("from_run", "given", "note")}
            meta = {**here_from, **meta} if "from_run" not in meta else meta
        else:
            meta = {"saved_round": None, "compiled": None, "stopped": False, **here_from}
        found[rel] = (data, meta)
    for f in sorted((src / "drafts").glob("Candidate/**/*.lean")):
        rel = f.relative_to(src / "drafts").as_posix()
        prior = before.get(rel) or {}
        if f.is_symlink() or not f.is_file() or not MODULE_PATH.match(rel) or not prior.get("set_apart"):
            continue
        here = ws / rel
        if here.is_file() and _sha(here.read_bytes()) != prior.get("held_sha256"):
            continue  # the agent saved something else at that path since: that is the newer work
        meta = {k2: prior.get(k2) for k2 in kept if k2 in prior or k2 not in ("from_run", "given", "note")}
        found[rel] = (f.read_bytes(), {**here_from, **meta} if "from_run" not in meta else meta)
    out = []
    for rel, (data, meta) in sorted(found.items()):
        if held.get(rel) == data or (rel in held and rel in swapped and swapped[rel] == hashlib.sha256(data).hexdigest()):
            continue  # the accepted version, carried (or the replacement the earlier session held for it)
        out.append({"path": rel, "text": data, "set_apart": rel in held, "lines": len(data.decode("utf-8", "replace").splitlines()),
                    "sha256": _sha(data), **meta, **({"held_sha256": _sha(held[rel])} if rel in held else {})})
    return out


def under_lock(stage: str | None, receipt: dict) -> bool:
    """Whether Lean is asked if an accepted submission has the locked checker (core.open_lane.lock.same_checker):
    a scored proof of the seed check, whose count is the locked checker's only then, and a lemma of the scaling
    question, whose statement is about the locked checker only then."""
    if receipt.get("status") != "accepted":
        return False
    if stage == "seed_check":
        return (receipt.get("scoring") or {}).get("status") == "scored"
    return stage in ("scaling", "cost") and receipt.get("claim_kind") == "auxiliary"  # the cost round's theorem too


def compiler_showed(path: Path) -> int:
    """How many compiles of the session in `path` printed something that matches an expression its surface
    forbids (tools.jsonl, `showed`): the agent can ask Lean about the whole library, and this is where that
    would be seen. A match is a reason to read the log, not a verdict: the agent's own names can match too."""
    log = Path(path) / "tools.jsonl"
    if not log.is_file():
        return 0
    n = 0
    for line in log.read_text().splitlines():
        try:
            n += bool((json.loads(line).get("outcome") or {}).get("showed"))
        except ValueError:
            pass
    return n


def _shortened(value, run_dir):
    """Every string in a receipt's fields as the agent sees them, its paths made short (shorten_paths)."""
    if isinstance(value, str):
        return shorten_paths(value, run_dir)
    if isinstance(value, dict):
        return {k: _shortened(v, run_dir) for k, v in value.items()}
    if isinstance(value, list):
        return [_shortened(v, run_dir) for v in value]
    return value


def round_of(path: Path) -> int | None:
    """The round of a session folder <run>/round_<k>/attempt_<j>/open_lane, or None for a folder elsewhere."""
    m = ROUND_DIR.match(Path(path).parent.parent.name)
    return int(m.group(1)) if m else None


# What sessions made before a run had a surface could read: these folders of the Lean project, and the folders
# of the run's worked examples (session.json's `readable`). A session of today records its surface instead.
LEGACY_READABLE = ("CompactCheck/", "docs/", "examples/open_lane/max2_tiny_brute/", "examples/open_lane/max2_tiny_scored/",
                   "accept/", "README.md", "lean-toolchain", "lakefile.toml")


def service_box(sandbox: str | None) -> str:
    """The box the acceptance service compiles in (accept.py --mode): seatbelt when the run's own sandbox is
    seatbelt (a Mac, asked for by name), else hardened (Landlock where the kernel has it, else the service's
    process box, recorded as weak in every receipt)."""
    return "seatbelt" if sandbox == "seatbelt" else "hardened"


def replacements(cfg: dict) -> list[dict]:
    """open_lane.carried_replace, read: each entry's file found (a path of this repository, or any path) and
    hashed. core.run_config has checked its shape."""
    out = []
    for r in (cfg.get("open_lane") or {}).get("carried_replace") or []:
        with_ = Path(str(r["with"])).expanduser()
        with_ = with_ if with_.is_absolute() else REPO_ROOT / with_
        if with_.is_symlink() or not with_.is_file():
            raise ToolError(f"open_lane.carried_replace: {r['with']} (for {r['path']}) is not a file")
        out.append({"path": r["path"], "with": str(with_.resolve()), "replaces_sha256": str(r["replaces_sha256"]).lower(),
                    "note": str(r.get("note") or "").strip()})
    return out


def unused_replacements(swaps: list[dict], carried: list[dict]) -> None:
    """In a run's first round every replacement must be taken: a carried module of that path, in the version the
    replacement was made for. Otherwise the config is about another state of the earlier run, and the run does not
    start. (In a later round the path may have a newer accepted version, which is carried as it is.)"""
    by_path = {m["path"]: m for m in carried}
    for r in swaps:
        m = by_path.get(r["path"])
        if m is None:
            raise ToolError(f"open_lane.carried_replace: no carried module {r['path']}")
        have = hashlib.sha256(Path(m["source"]).read_bytes()).hexdigest()
        if have != r["replaces_sha256"]:
            raise ToolError(f"open_lane.carried_replace: the carried {r['path']} has sha256 {have}, and the replacement "
                            f"was made for {r['replaces_sha256']}")


class Session:
    def __init__(self, path: Path):
        self.path = Path(path)
        self.state_path = self.path / "session.json"
        self.state = json.loads(self.state_path.read_text())
        self.workspace = self.path / "workspace"
        self.workspace.mkdir(parents=True, exist_ok=True)
        (self.workspace / "out").mkdir(exist_ok=True)
        self.lean_project = Path(self.state["lean_project"])

    # creation ------------------------------------------------------------------------------
    @classmethod
    def create(cls, path: Path, cfg: dict, model: str, entries: list[dict], run_path: Path, stage: dict | None = None,
               log=None, role: dict | None = None) -> "Session":
        """Make (or reopen) the session folder of an attempt. Budgets carry over if it exists. `log`, when given,
        gets a line per carried module as it is compiled.

        `stage` makes it a session after the proof rounds (core.open_lane.stages): its name (seed_check or
        scaling), the lock of the proof it is about (core.open_lane.lock) and that proof's submission folder.
        Such a session starts from the locked proof's modules alone, the locked ones cannot be changed in it,
        and `entries` are the networks it works on (for the seed check, the second network).

        `role` makes it a session of an agent after a free run's proof agent that goes on from the run's workspace
        as a proof round does (core.open_lane.roles: the wrongness rounds, the supervisor): its name, the claim of
        its scored submissions (`wrong`, or `either` for a session that says which per submission) and whether
        read_file serves the run's record (Run/)."""
        path = Path(path)
        path.mkdir(parents=True, exist_ok=True)
        state_path = path / "session.json"
        if state_path.exists():
            session = cls(path)
            k = round_of(path) or 0
            if session.state.get("py_files") == "pending":  # interrupted while putting them in place: again
                session._place_python(python_workspace_from(Path(run_path), k))
            if session.state.get("drafts") == "pending":
                session._place_drafts(draft_modules(Path(run_path), k, carried_modules(Path(run_path), k))
                                      or (start_drafts(cfg) if k == 1 and not session.state.get("stage") else []))
            if session.state.get("carried") == "pending":  # interrupted while compiling them: do it again
                session._carry(carried_modules(Path(run_path), k), log)
            return session
        ol = cfg["open_lane"]
        work = ol["work_dir"] or str(run_path / "open_lane_work")
        state = {
            "lean_project": str(Path(ol["lean_project"]).expanduser().resolve()),
            "work_dir": str(Path(work).expanduser().resolve()),
            "repo": str(REPO_ROOT),
            "model": model,
            "networks": {e["id"]: {"setting": e["setting"], "n_inputs": e["n_inputs"]} for e in entries},
            "budgets": {"lean_check": int(ol["compile_calls"]), "submit_candidate": int(ol["submissions"]),
                        "run_python": int(ol["python_calls"])},
            "compile_seconds": float(ol.get("compile_seconds") or COMPILE_SECONDS),
            "used": {"lean_check": 0, "submit_candidate": 0, "run_python": 0},
            "limits": {"time_limit_s": cfg["time_limit_s"], "memory_limit_mb": cfg["memory_limit_mb"],
                       "max_proof_mb": cfg["max_proof_mb"], "threads_per_recipe": cfg["threads_per_recipe"]},
            "sandbox": cfg["sandbox"],
            "sandbox_dir": cfg["sandbox_dir"],
            "surface": surfaces.of_run(cfg),
            "knowledge": ol.get("knowledge", "minimal"),
            "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        }
        if workflow.is_compiled(cfg):  # the service runs the checker: no claimed count, no instance (open_lane.instance)
            state["instance"] = workflow.COMPILED
        names = neutral.of_run(cfg, [e["id"] for e in entries])
        if names:  # the agent's names for the network and the worked example (core.open_lane.neutral)
            state["neutral"] = names
        offered_libraries = libraries.of_run(cfg)  # whole libraries of general mathematics to search and read (Mathlib)
        if offered_libraries:  # a run that offers none records none, as every session before there were any
            state["libraries"] = offered_libraries
        k = round_of(path)
        carried = carried_modules(Path(run_path), k) if k and not stage else []
        state["carried_replace"] = replacements(cfg) if carried else []
        if k == 1 and carried:
            unused_replacements(state["carried_replace"], carried)  # a replacement no carried module takes: refused
        drafts = draft_modules(Path(run_path), k, carried) if k and not stage else []
        if k == 1 and not stage and not drafts:
            drafts = start_drafts(cfg)  # the modules the person running a fresh run gives it to start from
        python = python_workspace_from(Path(run_path), k) if k and not stage else []
        state["carried"] = "pending" if carried else []
        state["drafts"] = "pending" if drafts else []
        state["py_limits"] = {"mb": float(ol["python_workspace_mb"]), "files": int(ol["python_workspace_files"])}
        state["py_files"] = "pending" if python else {}
        if stage:
            state["stage"] = stage
        if role:
            state["role"] = role
        if workflow.is_scheduled(cfg) and k and (not stage or workflow.is_free(cfg)):
            # a proof round of a python_then_lean run or of a free run: its phase, and the research tools. Every
            # session of a free run is a free session, those after the proof rounds too (core.open_lane.roles); in
            # a python_then_lean run the sessions after the proof rounds keep the five tools
            phase = workflow.FREE if workflow.is_free(cfg) else workflow.phase(cfg, k)
            state["workflow"] = {"mode": workflow.mode(cfg), "phase": phase,
                                 "research": {"mb": float(ol["research_workspace_mb"]), "files": int(ol["research_workspace_files"])}}
        guide = {}
        if workflow.is_free(cfg) and k:
            # what a free run gives the agent to read beside the prompt: the checker contract (guide/checker.md)
            from ..model_folder import load_model_folder
            from ..run_config import resolve
            from . import free_prompt

            guide = free_prompt.guide_files(cfg, load_model_folder(resolve(model)), entries)
            guide = {rel: neutral.shown(text, state.get("neutral")) for rel, text in guide.items()}
            for rel, text in guide.items():
                (path / rel).parent.mkdir(parents=True, exist_ok=True)
                (path / rel).write_text(text)
            state["guide"] = sorted(guide)
        tmp = path / "session.json.tmp"
        tmp.write_text(json.dumps(state, indent=1))
        tmp.replace(state_path)
        session = cls(path)
        if stage:
            session._seed_stage()
        else:
            if python:
                session._place_python(python)
            if drafts:
                session._place_drafts(drafts)
            if carried:
                session._carry(carried, log)
        return session

    def surface(self) -> dict:
        """What this session shows of the Lean project (core.open_lane.surface)."""
        if self.state.get("surface"):
            return self.state["surface"]
        return surfaces.legacy(list(self.state.get("readable") or LEGACY_READABLE), self.state.get("knowledge", "minimal"))

    # the workflow: a proof round of a python_then_lean run ----------------------------------------
    def phase(self) -> str | None:
        """discovery or formalization in a python_then_lean run's proof round, free in a free run's; None
        otherwise."""
        return (self.state.get("workflow") or {}).get("phase")

    def free(self) -> bool:
        """A proof round of a free run (core.open_lane.workflow): the agent chooses the order of Python and Lean."""
        return self.phase() == workflow.FREE

    def set_evaluator(self, values: dict) -> None:
        """The evaluator's numbers of a free round (T, K, E, B, c and the finishing cost to beat), as its prompt
        says them: a receipt's and a preview's `arithmetic` is worked out from them (core.open_lane.free_prompt)."""
        if self.state.get("evaluator") != values:
            self.state["evaluator"] = values
            self._save()

    def _arithmetic(self, count, length) -> dict | None:
        """The fraction, finishing cost and score that follow from a count and a length; None outside a free round."""
        ev = self.state.get("evaluator")
        if not isinstance(ev, dict) or count is None or length is None:
            return None
        from . import free_prompt

        if ev.get("claim") == "wrong":  # a wrongness round: scored on what the best proof of correct inputs left open
            from . import roles

            return roles.wrong_arithmetic(ev, int(count), int(length))
        return free_prompt.arithmetic(ev, int(count), int(length))

    @property
    def compiled(self) -> bool:
        """Whether this session's scored proofs have no instance theorem: the service runs the checker compiled
        (open_lane.instance compiled)."""
        return self.state.get("instance") == workflow.COMPILED

    def libraries(self) -> list[dict]:
        """The libraries of general mathematics this session's run lets the agent search and read
        (core.open_lane.libraries); none for a run that offers none."""
        return self.state.get("libraries") or []

    @property
    def tools(self) -> dict:
        """The tools this session offers: the research inventory in a python_then_lean proof round, else the five;
        each as a run with or without an instance theorem words them. In a run that offers libraries,
        search_library and read_file say so and search_library takes `library` and `under`."""
        table = tool_table(bool(self.phase()), self.compiled, self.free())
        libs = self.libraries()
        names = self.state.get("neutral")
        role = self.state.get("role") or {}
        if not libs and not names and not role:
            return table
        key = (id(table), tuple(lib["name"] for lib in libs), bool(names), role.get("name"))
        if getattr(self, "_library_tools", (None, None))[0] != key:
            made = libraries.extend_tools(table, libs) if libs else table
            if role.get("claim") or role.get("record"):
                import copy

                made = copy.deepcopy(made)
                # on a network that reads real numbers the count is of cells (the Lean service's policy v25)
                many, asked = (("cells", "WrongCellsBound n graph w task") if role.get("cells") else
                               ("inputs", "n ≤ numWrong graph w task"))
                if role.get("claim") == "wrong":
                    made["submit_candidate"]["description"] += (
                        f" In this session a scored submission is a proof of wrong {many}: the service asks for "
                        f"{asked}, and the receipt's count is of wrong {many}.")
                elif role.get("claim") == "either":
                    made["submit_candidate"]["description"] += (
                        f" A scored submission is a proof of correct {many} unless its scored block says \"claim\": \"wrong\": "
                        f"then the service asks for {asked}, and the receipt's count is of wrong {many}.")
                if role.get("record"):
                    made["read_file"]["description"] += (" Also the run's record, read-only: a path under Run/, as the "
                                                         "prompt lists them.")
            named = neutral.shown_deep(made, names)  # what the tools say, in the agent's names
            self._library_tools = (key, made if named == made else named)
        return self._library_tools[1]

    def tool_names(self) -> list[str]:
        return list(self.tools)

    def _research_limits(self) -> dict:
        return self.state["workflow"]["research"]

    def _candidate(self, candidate_id, question, required: bool) -> dict:
        """A discovery Lean call names the candidate it is about (a record in Research/candidates/) and the
        question it settles; a formalization call may name a candidate."""
        if candidate_id is None and question is None and not required:
            return {}
        if not isinstance(candidate_id, str) or not research.CANDIDATE.match(f"{research.PREFIX}/candidates/{candidate_id}.json"):
            raise ToolError("candidate_id must name a candidate record you saved: Research/candidates/<id>.json, given as <id>")
        try:
            research.read_bytes(self.run_dir(), f"{research.PREFIX}/candidates/{candidate_id}.json")
        except research.ResearchError:
            raise ToolError(f"no candidate record Research/candidates/{candidate_id}.json: write it with research_write first")
        if required and (not isinstance(question, str) or len(question.strip()) < 10):
            raise ToolError("question must say the specific uncertainty this Lean call settles for the candidate (a sentence or more)")
        if question is not None and (not isinstance(question, str) or len(question) > 2000):
            raise ToolError("question must be text of at most 2,000 characters")
        return {"candidate_id": candidate_id, **({"question": question.strip()} if question else {})}

    def _probe(self, kind: str, cap: float | None, info: dict) -> dict:
        try:
            return workflow.probe_reserve(self.run_dir(), kind, cap, {"round": round_of(self.path), **info})
        except workflow.ProbeRefused as exc:
            raise ToolError(f"{exc}. Python research (run_python, research_write) stays available; full Lean "
                            "formalization comes in the formalization phase, with its own budgets")

    def _offered(self, oleans: dict, protected: str | None = None, timeout_s: float = EARLY_WORD_TIMEOUT_S) -> dict | None:
        """In a run that holds proofs to its surface: whether these compiled modules use only what the run
        offers of the Lean project's library, for the agent. None when the run has no such rule, or when Lean
        could not be asked (a module that was just compiled is asked about again when it is submitted)."""
        surface = self.surface()
        if not offered.applies(surface):
            return None
        try:
            verdict = offered.of_oleans(surface, self.lean_project, oleans, protected, timeout_s=timeout_s)
        except Exception:  # the compile's result must reach the agent whatever this question does
            return None
        return {"clean": verdict["clean"], "note": offered.note(verdict)}

    # a session after the proof rounds: the locked proof --------------------------------------
    def _lock(self) -> dict | None:
        return (self.state.get("stage") or {}).get("lock")

    LOCKED_PROOF = "locked_proof.json"  # in the Python workspace of a session after the proof rounds

    def _locked_proof(self, stage: dict) -> dict | None:
        """The locked proof's certificate and plan as they were submitted, with what its receipt says, for the
        Python workspace of a session after the proof rounds (py/locked_proof.json: run_python finds it there
        and read_file reads it). A proof whose checker the service ran has them in its submission's manifest
        and in none of its modules, so without this file a session cannot make the run the lock is about (a
        reading without it had to build a certificate and a plan of its own). They are the agent's own data:
        nothing here is trusted or locked. None when the submission's files cannot be read."""
        try:
            manifest = json.loads((Path(stage["submission"]) / "manifest.json").read_text())
            receipt = json.loads((Path(stage["submission"]) / "receipt.json").read_text())
        except (OSError, ValueError):
            return None
        scored = manifest.get("scored") if isinstance(manifest.get("scored"), dict) else {}
        scoring = receipt.get("scoring") if isinstance(receipt.get("scoring"), dict) else {}
        text = json.dumps({
            "what": "The certificate and the plan the locked proof was accepted with, as submitted, and what the "
                    "service's receipt says of that submission.",
            "network": manifest.get("network"), "checker": scored.get("checker"), "sound": scored.get("sound"),
            "certificate": scored.get("certificate") or [], "plan": scored.get("plan"),
            "certified_count": receipt.get("certified_count"), "bill": scoring.get("bill"), "length": scoring.get("length"),
            "description_size": scoring.get("description_size"), "plan_bits": scoring.get("plan_bits")}, indent=1)
        data = self._in_agent_names(text.encode())  # the network by the name this run's agent has for it
        return {"path": self.LOCKED_PROOF, "data": data, "bytes": len(data), "sha256": _sha(data)}

    def _seed_stage(self) -> None:
        """The locked proof in the workspace: its locked modules as they were submitted, and its other
        modules (the instance for the network it was proved on) to read and adapt. Nothing is compiled. Its
        certificate and plan go into the Python workspace (`_locked_proof`)."""
        stage = self.state["stage"]
        given = [g for g in [self._locked_proof(stage)] if g is not None]
        # a stage may give more (the scaling proofs after a run do: core/open_lane/scaling/workspace.py): files for
        # the Python workspace (`python_given`: a path with its text, or with a file to copy) and modules to read
        # and import (`extra_modules`: path -> text); none of it is locked
        for item in stage.get("python_given") or []:
            if "source" in item:  # a file as an earlier session left it (it may not be text)
                src = Path(item["source"])
                if not src.is_file() or src.is_symlink():
                    continue
                data = src.read_bytes()
            else:
                data = item["text"].encode()
            given.append({"path": item["path"], "data": data, "bytes": len(data), "sha256": _sha(data)})
        if given and self._python_enabled():
            self._place_python(given)
        for rel, text in stage["lock"]["modules"].items():
            dst = self.workspace / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(text)
        for rel in stage["lock"]["free"]:
            src = Path(stage["submission"]) / rel
            if MODULE_PATH.match(rel) and src.is_file() and not src.is_symlink():
                dst = self.workspace / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(src.read_bytes())
        for rel, text in (stage.get("extra_modules") or {}).items():
            if rel in stage["lock"]["modules"] or not MODULE_PATH.match(rel):
                continue
            dst = self.workspace / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(text)

    def compile_uncharged(self, path: str, seconds: float) -> dict:
        """One module of the workspace compiled by the service as a lean_check of it with no edits compiles it
        (in a session with a lock, the lock applied first), at no charge to the session's budgets and outside
        its clock: {compiled, seconds, errors}. For what the pipeline compiles itself before a session begins.
        Only in a run whose checkers the service runs compiled: elsewhere a compile names a claimed count."""
        if not self.compiled:
            raise ToolError("a module is compiled outside a session's budgets only in a run whose checkers the service runs compiled")
        if not MODULE_PATH.match(path) or not (self.workspace / path).is_file():
            raise ToolError(f"{path} is not a module of this session's workspace")
        network = sorted(self.state["networks"])[0]
        t0 = time.monotonic()
        try:
            self._apply_lock(network, 0, None, None)
        except ToolError as exc:
            return {"compiled": False, "seconds": 0.0, "errors": [f"the lock could not be applied: {exc}"]}
        res = self._service(["compile", str(self.workspace), path, "--model", self.state["model"], *self._network_args(network),
                             "--claimed", "0"], seconds)
        text = shorten_paths((res.get("messages") or res.get("error") or "").strip(), self.run_dir())
        return {"compiled": bool(res.get("ok")), "seconds": round(time.monotonic() - t0, 1),
                "errors": [] if res.get("ok") else (error_lines(text, 3) or [text[:300] or "no message"])}

    def _apply_lock(self, network: str, claimed_count: int, certificate: list | None, plan: list | None = None) -> dict | None:
        """Before anything is compiled or submitted in a session with a lock: every locked module is written
        into the workspace again from the lock, for this call (the names of the protected modules it was
        written against replaced by those of this call's network, claimed count, certificate and plan, and
        nothing else). So what the service sees of the checker is the locked text whatever the session did.
        Returns what was applied, for the submission's record."""
        lock = self._lock()
        if not lock:
            return None
        from .lock import LockError, protected_names, renamed, renames

        new, pairs = None, {}
        if lock["protected"]:
            try:
                now = protected_names(self.lean_project, neutral.alias_of(network, self.state.get("neutral")) or network,
                                      claimed_count, certificate, plan if isinstance(plan, list) else None)
            except LockError as exc:
                raise ToolError(str(exc))
            new, pairs = now["claim"], renames(lock, now)
        for rel, text in lock["modules"].items():
            dst = self.workspace / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(renamed(text, pairs))
        return {"digest": lock["digest"], "protected_from": lock["protected"], "protected_to": new, "renames": pairs,
                "modules": sorted(lock["modules"])}

    def _place_python(self, files: list[dict]) -> None:
        """Put the Python workspace a new session starts with in place (python_workspace_from), within the
        session's limits, the most recently saved files first."""
        dst = self.path / PY_DIR
        shutil.rmtree(dst, ignore_errors=True)
        dst.mkdir()
        cap, most, total, kept = self.state["py_limits"]["mb"] * MIB, self.state["py_limits"]["files"], 0, {}
        for f in sorted(files, key=lambda f: (bool(f.get("from_run")), -(f.get("saved_round") or 0), f["path"])):
            if len(kept) >= most or total + f["bytes"] > cap:
                continue
            (dst / f["path"]).parent.mkdir(parents=True, exist_ok=True)
            (dst / f["path"]).write_bytes(f["data"])
            total += f["bytes"]
            kept[f["path"]] = {k: f[k] for k in ("bytes", "sha256", "saved_round", "from_run") if k in f}
        self.state["py_files"] = dict(sorted(kept.items()))
        self._save()

    def put_python(self, rel: str, data: bytes) -> None:
        """A file the pipeline gives this session's Python workspace before it begins: the covered function of
        the run's best proof as the pipeline checked it (and the one of its best proof of wrong inputs), for a
        session that works on what those proofs left (core.open_lane.roles). It replaces a file of that name."""
        if not self._python_enabled():
            return
        dst = self.path / PY_DIR / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        self.state["py_files"][rel] = {"bytes": len(data), "sha256": _sha(data), "saved_round": round_of(self.path)}
        self._save()

    def _python_enabled(self) -> bool:
        """Sessions made before the Python workspace have none: their run_python is as it was."""
        return isinstance(self.state.get("py_limits"), dict) and isinstance(self.state.get("py_files"), dict)

    def _collect_python(self, root: Path, call: int) -> dict:
        """After a run_python call: the workspace becomes what the call left in its folder's py/, within the
        limits (files that did not change are kept first, then the changed ones, smallest first). What was
        not kept is said, with why. A py/ the program removed or replaced by a link leaves the workspace as
        it was."""
        old = self.state.get("py_files") or {}
        if root.is_symlink() or not root.is_dir():
            return {"not_kept": ["py/ was removed or replaced by the program: the workspace stays as it was"]}
        files, passed = workspace_files(root)
        entries = []
        for rel, path in files.items():
            try:
                entries.append((rel, path.read_bytes()))
            except OSError:
                passed.append(rel)
        same = [(r, d) for r, d in entries if (old.get(r) or {}).get("sha256") == _sha(d)]
        new = sorted(((r, d) for r, d in entries if (old.get(r) or {}).get("sha256") != _sha(d)), key=lambda e: (len(e[1]), e[0]))
        cap, most = self.state["py_limits"]["mb"] * MIB, self.state["py_limits"]["files"]
        kept, over, total = [], [], 0
        for r, d in same + new:
            if len(kept) < most and total + len(d) <= cap:
                kept.append((r, d))
                total += len(d)
            else:
                over.append(r)
        staging, cur, gone = (self.path / f"{PY_DIR}.new", self.path / PY_DIR, self.path / f"{PY_DIR}.old")
        for d in (staging, gone):
            shutil.rmtree(d, ignore_errors=True)
        staging.mkdir()
        for r, d in kept:
            (staging / r).parent.mkdir(parents=True, exist_ok=True)
            (staging / r).write_bytes(d)
        if cur.exists():
            cur.rename(gone)
        staging.rename(cur)
        shutil.rmtree(gone, ignore_errors=True)
        meta, saved = {}, []
        for r, d in kept:
            prev = old.get(r) or {}
            if prev.get("sha256") == _sha(d):
                meta[r] = prev
            else:
                meta[r] = {"bytes": len(d), "sha256": _sha(d), "saved_round": round_of(self.path), "saved_call": call}
                saved.append(f"py/{r} ({len(d):,} bytes)")
        self.state["py_files"] = dict(sorted(meta.items()))
        self._save()
        in_box = {r for r, _ in entries}
        out = {"saved": saved, "removed": [f"py/{r}" for r in old if r not in in_box and r not in passed],
               "not_kept": [f"py/{r}: over the workspace's limit ({self.state['py_limits']['mb']:g} MB, "
                            f"{most} files)" for r in over]
                           + [f"py/{r}: not a plain file with one name of letters, digits and _ . -" for r in passed]}
        return {k: v for k, v in out.items() if v}

    def _place_drafts(self, drafts: list[dict]) -> None:
        """Put the agent's unfinished modules in place (draft_modules): at their own path in the workspace, or in
        drafts/ when a carried module holds the path. Nothing is compiled."""
        for d in drafts:
            dst = (self.path / "drafts" if d["set_apart"] else self.workspace) / d["path"]
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(self._in_agent_names(d["text"]))
        self.state["drafts"] = [{k: v for k, v in d.items() if k != "text"} for d in drafts]
        self._save()

    def _in_agent_names(self, data: bytes) -> bytes:
        """A module that comes from outside this run's sessions (a start draft, a module carried from an earlier
        run, a replacement) as this run's agent names things: in a run with neutral names, the network's own
        module names become the alias's (core.open_lane.neutral). A module written in this run is unchanged."""
        names = self.state.get("neutral")
        if not names:
            return data
        try:
            return neutral.shown(data.decode("utf-8"), names).encode("utf-8")
        except UnicodeDecodeError:
            return data

    def _carry(self, carried: list[dict], log=None) -> None:
        """Put the carried modules in the workspace and compile them there, in import order (not charged). A
        module the run's config replaces (open_lane.carried_replace) is put there as the replacement, where the
        carried version is the one the replacement was made for."""
        swaps = {r["path"]: r for r in self.state.get("carried_replace") or []}
        replaced = {}
        for m in carried:
            dst = self.workspace / m["path"]
            dst.parent.mkdir(parents=True, exist_ok=True)
            data = Path(m["source"]).read_bytes()
            r = swaps.get(m["path"])
            if r and hashlib.sha256(data).hexdigest() == r["replaces_sha256"]:
                data = Path(r["with"]).read_bytes()
                replaced[m["path"]] = {"replaces_sha256": r["replaces_sha256"], "sha256": hashlib.sha256(data).hexdigest(),
                                       "note": r.get("note") or ""}
            dst.write_bytes(self._in_agent_names(data))
        out = []
        for m in carried:
            t0 = time.monotonic()
            cmd = ["compile", str(self.workspace), m["path"], "--model", self.state["model"], *self._network_args(m["network"]),
                   "--claimed", str(m["claimed_count"])]
            if m["certificate"]:
                cpath = self.path / "carried_certificate.json"
                cpath.write_text(json.dumps(m["certificate"]))
                cmd += ["--certificate", str(cpath)]
            if m["network"] in self.state["networks"]:
                res = self._service(cmd, COMPILE_TIMEOUT_S)
            else:
                res = {"ok": False, "error": f"{m['network']} is not one of this run's networks"}
            text = (res.get("messages") or res.get("error") or "").strip()
            entry = {k: v for k, v in m.items() if k not in ("source", "certificate")}
            entry.update(lines=len((self.workspace / m["path"]).read_text().splitlines()), compiled=bool(res.get("ok")),
                         errors=[] if res.get("ok") else (error_lines(text, 3) or [text[:300]]),
                         seconds=round(time.monotonic() - t0, 1))
            if m["path"] in replaced:
                entry["replaced"] = replaced[m["path"]]
            out.append(entry)
            if log:
                why = shorten_paths(" | ".join(entry["errors"]), self.run_dir())[:300]
                log(f"carried {m['path']}: " + (f"compiled in {entry['seconds']:.0f} s" if entry["compiled"]
                                                else f"did not compile ({entry['seconds']:.0f} s): {why}")
                    + (" (replaced)" if m["path"] in replaced else ""))
        self.state["carried"] = out
        self._save()

    def reload(self) -> None:
        """Re-read the saved state: the tools run in the MCP server's process, which saves its counters here."""
        self.state = json.loads(self.state_path.read_text())

    def _save(self) -> None:
        tmp = self.path / "session.json.tmp"
        tmp.write_text(json.dumps(self.state, indent=1))
        tmp.replace(self.state_path)

    def _log(self, tool: str, args: dict, outcome: dict, seconds: float) -> None:
        def short(v):  # a long text cut, at any depth (an edit's old and new texts)
            if isinstance(v, str):
                return v if len(v) < 2000 else v[:2000] + f"... ({len(v)} chars)"
            if isinstance(v, dict):
                return {k: short(x) for k, x in v.items()}
            return [short(x) for x in v] if isinstance(v, list) else v

        line = {"at": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "tool": tool, "args": short(args), "outcome": outcome,
                "seconds": round(seconds, 2)}
        with open(self.path / "tools.jsonl", "a") as f:
            f.write(json.dumps(line) + "\n")

    def _spend(self, tool: str) -> None:
        used, budget = self.state["used"][tool], self.state["budgets"][tool]
        if used >= budget:
            raise ToolError(f"the {tool} budget of this session ({budget} calls) is used up")
        self.state["used"][tool] = used + 1
        self._save()

    def remaining(self) -> dict:
        """What is left of the session's budgets, and, once the backend has started its clock, the seconds left
        before the time kept for the agent's answer."""
        out = {t: self.state["budgets"][t] - self.state["used"][t] for t in self.state["budgets"]}
        left = self.seconds_left()
        if left is not None:
            out["seconds"] = max(0, int(left))
        if self.phase() == workflow.DISCOVERY:
            try:
                out["discovery_lean_allowance"] = workflow.probe_left(self.run_dir())
            except workflow.WorkflowError:
                pass
        return out

    # the session's clock ---------------------------------------------------------------------
    def start_clock(self, seconds: float, reserve: float) -> None:
        """Start the clock of one run of the agent (the backend does, before each run): the run may last
        `seconds`, and its last `reserve` seconds are kept for the agent's answer. Kept in session.json, which the
        tools' server reads when it starts. The deadline is kept on the monotonic clock, as the backend's own
        limit on the run is, and on the wall clock, which seconds_left falls back to."""
        self.reload()  # the tools' server of an earlier run saved its counters here
        now_m, now_w = _monotonic(), _wall()
        self.state["clock"] = {"seconds": float(seconds), "reserve_s": float(reserve), "started": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                               "monotonic_deadline": now_m + float(seconds), "wall_deadline": now_w + float(seconds)}
        self._save()

    def seconds_left(self) -> float | None:
        """Seconds before the time kept for the agent's answer, or None when no clock was started (a session
        made before there was one). The monotonic clock is the backend's (a machine asleep does not use up the
        run), and is shared by its processes; should it not be (it says more than the run's length is left, or
        less than the wall clock does), the wall clock decides."""
        clock = self.state.get("clock")
        if not clock:
            return None
        wall = clock["wall_deadline"] - _wall()
        left = clock["monotonic_deadline"] - _monotonic()
        if not wall - 5 <= left <= clock["seconds"] + 5:
            left = wall
        return left - clock["reserve_s"]

    def compile_seconds(self) -> float:
        """One lean_check's limit unless the call asks for more (open_lane.compile_seconds; a session made
        before the setting existed has the default)."""
        return float(self.state.get("compile_seconds") or COMPILE_SECONDS)

    def _time_for_call(self) -> float | None:
        """The seconds a tool call may take: None without a clock; refused when none are left, before anything
        of the call is spent."""
        left = self.seconds_left()
        if left is not None and left <= 0:
            raise ToolError(TIME_UP.format(reserve=self.state["clock"]["reserve_s"]))
        return left

    # the service, called as a program: the pipeline is a client of it, never a second service ---------
    def _service(self, args: list[str], timeout_s: float) -> dict:
        """One command of the service, stopped after timeout_s with every process it started."""
        cmd = [sys.executable, "-B", str(self.lean_project / "scripts" / "accept.py")] + args + \
              ["--repo", self.state["repo"], "--work", self.state["work_dir"], "--mode", service_box(self.state.get("sandbox")),
               "--knowledge", self.state.get("knowledge", "minimal")]
        # Under Claude Code and Codex the tools run in the tools' server, whose environment the CLI made (a short
        # list, no key). A backend whose tools run in its own process, which holds the key (openai_backend.py),
        # gives the session the environment its programs get instead (`environment`).
        given = getattr(self, "environment", None)
        env = dict(given) if given is not None else \
            {k: v for k, v in os.environ.items() if k not in ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "OPENAI_API_KEY", "CODEX_API_KEY")}
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
        except OSError as exc:
            return {"status": "error", "ok": False, "error": f"the service could not be started: {exc}"}
        with proc:
            try:
                out, err = proc.communicate(timeout=max(1.0, float(timeout_s)))
            except subprocess.TimeoutExpired:
                kill_tree(proc.pid)
                proc.wait()
                return {"status": "timeout", "ok": False, "timed_out": True,
                        "error": f"the service did not answer within {timeout_s:.0f} s"}
            except BaseException:  # the session itself is being stopped: the service goes with it
                kill_tree(proc.pid)
                raise
        try:
            return json.loads(out)
        except ValueError:
            return {"status": "error", "ok": False, "error": f"the service failed: {(err or out)[-1500:]}"}

    def _network_args(self, network: str) -> list[str]:
        """The network of a compile, as the service is told it: its own id, and in a run with neutral names the
        alias its protected modules are named for (the service's --as, policy v23: Protected.N_model)."""
        alias = neutral.alias_of(network, self.state.get("neutral"))
        return ["--network", network] + (["--as", alias] if alias else [])

    def _network(self, network: str) -> dict:
        if network not in self.state["networks"]:
            raise ToolError(f"{network!r} is not one of this run's networks: {sorted(self.state['networks'])}")
        return self.state["networks"][network]

    # tools -------------------------------------------------------------------------------------
    MAX_EDITS = 200

    def _edited(self, path: str, edits) -> str:
        """The module saved at path with the edits applied in order: each edit's `old` must occur exactly once in
        the text as the edits before it left it, and is replaced by its `new`. No edits: the module as saved."""
        if not isinstance(edits, list) or len(edits) > self.MAX_EDITS or not all(
                isinstance(e, dict) and set(e) == {"old", "new"} and isinstance(e["old"], str) and isinstance(e["new"], str)
                for e in edits):
            raise ToolError(f"edits must be a list of at most {self.MAX_EDITS} objects {{\"old\": text, \"new\": text}}")
        src = self.workspace / path
        if src.is_symlink() or not src.is_file():
            raise ToolError(f"no module {path} in your workspace to edit: give its full source")
        text = src.read_text()
        for i, e in enumerate(edits, 1):
            first = text.find(e["old"]) if e["old"] else -1
            again = text.find(e["old"], first + 1) if first >= 0 else -1
            if first < 0 or again >= 0:
                n = "does not occur" if first < 0 else "occurs more than once"
                after = " as the edits before it left it" if i > 1 else ""
                raise ToolError(f"edit {i} of {len(edits)}: its old text {n} in {path}{after}; it must occur exactly once "
                                "(give more of the text around it). Nothing was saved or compiled.")
            text = text[:first] + e["new"] + text[first + len(e["old"]):]
        if len(text) > MAX_SOURCE:
            raise ToolError(f"the edited module would be longer than {MAX_SOURCE} characters")
        return text

    def _check_budget(self, tool: str) -> None:
        if self.state["used"][tool] >= self.state["budgets"][tool]:
            raise ToolError(f"the {tool} budget of this session ({self.state['budgets'][tool]} calls) is used up")

    def _late(self, deadline: float | None) -> float | None:
        """The seconds left for Lean's further questions after a call: the session's, and a discovery call's share."""
        left = self.seconds_left()
        if deadline is not None:
            rest = deadline - time.monotonic()
            left = rest if left is None else min(left, rest)
        return left

    def lean_check(self, path: str, source: str | None = None, network: str | None = None, claimed_count: int | None = None,
                   certificate: list | None = None, edits: list | None = None, candidate_id: str | None = None,
                   question: str | None = None, checker: str | None = None, plan: list | None = None,
                   max_seconds: int | None = None) -> dict:
        t0 = time.monotonic()
        args = {"path": path, "network": network, "claimed_count": claimed_count, "certificate": certificate}
        args.update({k: v for k, v in (("source", source), ("edits", edits), ("candidate_id", candidate_id),
                                       ("question", question), ("checker", checker), ("max_seconds", max_seconds))
                     if v is not None})
        if plan is not None:
            args["plan_entries"] = len(plan) if isinstance(plan, list) else None  # the log keeps the size, not the plan
        probe, outcome, saved = None, "infrastructure_error", None
        try:
            left = self._time_for_call()
            if not isinstance(path, str) or not MODULE_PATH.match(path):
                raise ToolError("path must be Candidate/<Name>.lean (identifiers only)")
            if (source is None) == (edits is None):
                raise ToolError("give either the module's full source or edits to the module saved at path")
            if source is not None and (not isinstance(source, str) or len(source) > MAX_SOURCE):
                raise ToolError(f"source must be a string of at most {MAX_SOURCE} characters")
            self._network(network)
            if claimed_count is None and self.compiled:
                claimed_count = 0  # nothing is claimed in such a run; the number only names a protected module
            if isinstance(claimed_count, bool) or not isinstance(claimed_count, int) or claimed_count < 0:
                raise ToolError("claimed_count must be a natural number")
            if checker is not None and (not isinstance(checker, str) or not CHECKER_NAME.match(checker)):
                raise ToolError("checker must be the name of your checker, a constant of your modules such as Candidate.MyChecker.D")
            if plan is not None and (not isinstance(plan, list) or not all(isinstance(v, int) and not isinstance(v, bool)
                                                                            and 0 <= v for v in plan)):
                raise ToolError("plan must be a list of natural numbers")
            if max_seconds is not None and (isinstance(max_seconds, bool) or not isinstance(max_seconds, int)
                                            or not 1 <= max_seconds <= COMPILE_TIMEOUT_S):
                raise ToolError(f"max_seconds must be a whole number of seconds from 1 to {COMPILE_TIMEOUT_S:,}")
            cap = float(max_seconds) if max_seconds is not None else self.compile_seconds()
            if path in ((self._lock() or {}).get("modules") or {}) and not (source is None and edits == []):
                raise ToolError(f"{path} is locked: this session runs the accepted checker unchanged. Write in another "
                                "module, which may import it; to compile it as it is, give `edits: []`.")
            discovery = self.phase() == workflow.DISCOVERY
            tag = self._candidate(candidate_id, question, required=discovery) if self.phase() else {}
            if edits is not None:
                source = self._edited(path, edits)
            src = self.workspace / path
            refused = self._refused_imports(path, source)
            if refused:  # nothing is compiled or spent; the source is kept, as every source is
                src.parent.mkdir(parents=True, exist_ok=True)
                src.write_text(source)
                raise ToolError(f"{refused}. {path} is saved, not compiled.")
            self._check_budget("lean_check")
            if discovery:
                try:
                    probe = self._probe("compile", cap if left is None else min(cap, left), {**tag, "path": path})
                except ToolError as exc:
                    src.parent.mkdir(parents=True, exist_ok=True)
                    src.write_text(source)  # the source is kept: it goes on to formalization as a draft
                    raise ToolError(f"{exc}. {path} is saved, not compiled.")
            self._spend("lean_check")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(source)  # saved before anything runs: a compile that is stopped loses nothing
            saved = {"lines": len(source.splitlines()), "sha256": hashlib.sha256(source.encode()).hexdigest()[:16]}
            self._apply_lock(network, claimed_count, certificate, plan)
            cmd = ["compile", str(self.workspace), path, "--model", self.state["model"], *self._network_args(network), "--claimed", str(claimed_count)]
            if certificate:
                cpath = self.path / "certificate.json"
                cpath.write_text(json.dumps(certificate))
                cmd += ["--certificate", str(cpath)]
            if checker is not None:
                cmd += ["--checker", checker]
            if plan is not None:
                ppath = self.path / "plan.json"
                ppath.write_text(json.dumps(plan))
                cmd += ["--plan", str(ppath)]
            limit = cap if left is None else min(cap, left)
            deadline = None
            if probe is not None:
                limit = min(limit, probe["reserved_s"])
                deadline = time.monotonic() + probe["reserved_s"]
            if checker is not None:  # the preview's last-bits runs take no more than the call has left
                cmd += ["--limit-s", f"{limit:.0f}"]
            res = self._service(cmd, limit)
            if res.get("status") == "timeout" and not res.get("messages"):  # stopped here, at the limit of the call
                if probe is not None and limit == probe["reserved_s"]:
                    why = f"the {limit:.0f} s left of the discovery phase's Lean allowance"
                elif limit < cap:
                    why = f"the {limit:.0f} s this session had left"
                elif max_seconds is not None:
                    why = f"the {limit:.0f} s this call asked for (max_seconds)"
                else:
                    why = (f"a compile's limit, {limit:.0f} s; a call may ask for up to {COMPILE_TIMEOUT_S:,} s with "
                           "max_seconds")
                res = {"ok": False, "timed_out": True, "module": module_name(path),
                       "messages": f"The compile was stopped: it did not finish within {why}. The module is saved. "
                                   "Lean prints a module's messages only when it has finished it, so nothing says where it "
                                   "stopped: to find a slow command, compile the module's parts in smaller modules."
                                   if limit >= cap else
                                   f"The compile was stopped: it did not finish within {why}. The module is saved.",
                       "seconds": round(limit)}
            if "error" in res and not res.get("messages"):
                raise ToolError(str(res["error"]))
            text = shorten_paths((res.get("messages") or "").strip(), self.run_dir())
            out = {"ok": bool(res.get("ok")), "timed_out": bool(res.get("timed_out")), "module": res.get("module"),
                   "protected_module": res.get("protected_module"), "protected_modules": res.get("protected_modules"),
                   "lines": saved["lines"],
                   "messages": excerpt(text) if text else "(no messages)", "seconds": res.get("seconds"),
                   "limit_s": round(limit)}
            if self.compiled:  # nothing is claimed: the network's own module is the one to import
                out["protected_module"] = res.get("network_module") or res.get("protected_module")
                del out["protected_modules"]
            if isinstance(res.get("scoring_preview"), dict):
                out["scoring_preview"] = {**res["scoring_preview"],
                                          "note": SCORING_PREVIEW_NOTE_COMPILED if self.compiled else SCORING_PREVIEW_NOTE}
                run_ = res["scoring_preview"].get("run")
                sums = self._arithmetic(run_.get("count"), run_.get("length")) if isinstance(run_, dict) else None
                if sums is not None:  # a free round: what the previewed run would come to, and that it is no receipt
                    out["scoring_preview"]["arithmetic"] = {**sums, "status": "provisional: a preview, not a receipt"}
            outcome = "timeout" if out["timed_out"] else "compiled" if out["ok"] else "compiler_error"
            logged = {"ok": out["ok"], "saved": saved, "messages": out["messages"][:500], "errors": error_lines(out["messages"])}
            if "scoring_preview" in out:
                logged["scoring_preview"] = {k: out["scoring_preview"].get(k) for k in
                                             ("checker", "counted_language", "offending", "description_size", "size_budget",
                                              "within_budget", "plan_bits", "plan_bits_budget", "plan_within_budget", "error")
                                             if k in ("checker", "counted_language", "offending", "description_size", "size_budget",
                                                      "within_budget", "error") or k in out["scoring_preview"]}
                if isinstance(out["scoring_preview"].get("last_bits"), dict):
                    lb = out["scoring_preview"]["last_bits"]
                    logged["scoring_preview"]["last_bits"] = {k: lb[k] for k in ("passes", "count", "bill", "holds_to",
                                                                                   "least_count_on_copies") if k in lb}
                    if lb.get("reason"):
                        logged["scoring_preview"]["last_bits"]["reason"] = str(lb["reason"])[:200]
                if isinstance(out["scoring_preview"].get("run"), dict):  # the compiled checker's run on the network
                    logged["scoring_preview"]["run"] = {k: out["scoring_preview"]["run"].get(k) for k in ("count", "bill", "length")}
            if out["timed_out"]:
                logged["timed_out"] = True
            showed = surfaces.matches(text, self.surface().get("forbidden") or [])
            if showed:  # Lean printed what the run does not show the agent (a #print, a goal, a suggestion): kept for review
                logged["showed"] = [line for _, _, line in showed[:5]]
            compiled = self.workspace / "out" / (path[: -len(".lean")] + ".olean")
            late = self._late(deadline)
            if out["ok"] and compiled.is_file() and (late is None or late >= LATE_QUESTION_S):
                said = self._offered({module_name(path): compiled},
                                     timeout_s=EARLY_WORD_TIMEOUT_S if late is None else min(EARLY_WORD_TIMEOUT_S, late))
                if said is not None and not said["clean"]:  # said now, while it costs a compile and not a submission
                    out["offered"] = said
                    logged["offered"] = False
            if probe is not None:
                out["discovery_check"] = {"outcome": outcome, "candidate_id": tag["candidate_id"],
                                          "note": "A compile is not an acceptance: only a receipt of submit_candidate says that a "
                                                  "lemma is proved." if outcome == "compiled" else
                                                  "Inconclusive: the compile did not finish." if outcome == "timeout" else
                                                  "The compiler's messages are above."}
                logged["discovery_check"] = {"outcome": outcome, **tag}
            elif tag:
                logged["candidate_id"] = tag["candidate_id"]
            if probe is not None:
                workflow.probe_settle(self.run_dir(), probe, time.monotonic() - t0, outcome, {"module_sha256": saved["sha256"]})
                probe = None
            out["remaining"] = self.remaining()
            self._log("lean_check", args, logged, time.monotonic() - t0)
            return out
        except ToolError as exc:
            self._log("lean_check", args, {"error": str(exc)}, time.monotonic() - t0)
            raise
        finally:
            if probe is not None:  # an error, or the session being stopped: settled as it stands
                workflow.probe_settle(self.run_dir(), probe, time.monotonic() - t0, outcome,
                                      {"module_sha256": (saved or {}).get("sha256")})

    MAX_DECLARED = 50  # research files a run_python call may declare as inputs, and as outputs

    def _declared(self, files, outputs) -> tuple[dict[str, bytes], list[str]]:
        """A research run_python call's declared inputs (their contents now) and outputs, checked."""
        inputs, outs = {}, []
        for name, value in (("files", files), ("outputs", outputs)):
            if value is None:
                continue
            if not isinstance(value, list) or len(value) > self.MAX_DECLARED or not all(isinstance(x, str) for x in value):
                raise ToolError(f"{name} must be a list of at most {self.MAX_DECLARED} paths Research/...")
        for path in files or []:
            try:
                research.check_path(path)
                inputs[path] = research.read_bytes(self.run_dir(), path)
            except research.ResearchError as exc:
                raise ToolError(f"files: {exc}")
        if sum(len(d) for d in inputs.values()) > self._research_limits()["mb"] * MIB:
            raise ToolError("files: the declared inputs are larger than the research folder may be")
        for path in outputs or []:
            try:
                research.check_path(path)
            except research.ResearchError as exc:
                raise ToolError(f"outputs: {exc}")
            if path in outs:
                raise ToolError(f"outputs: {path} is declared twice")
            outs.append(path)
        return inputs, outs

    def _experiment(self, call: int, code: str, network: str, inputs: dict[str, bytes], outs: list[str], found: dict[str, bytes],
                    ex, raised: str | None, limit_note: str | None) -> dict:
        """Keep one research run_python call as it happened, apart from the working files: its code, the inputs
        it was given, the outputs it wrote, whether it completed, and its diagnostics (experiments/<call>/,
        read-only). A failed or stopped call is marked incomplete and its outputs are kept only here."""
        d = self.path / "experiments" / f"{call:03d}"
        complete = ex.status == "ok" and raised is None
        status = "complete" if complete else "python_error" if ex.status == "ok" else ex.status
        rec = {"call": call, "round": round_of(self.path), "phase": self.phase(), "network": network,
               "code_sha256": research.sha(code.encode()), "status": status, "complete": complete,
               "runner_status": ex.status, "python_raised": raised, "diagnostics": (ex.error or limit_note or "")[-2000:],
               "runtime_s": ex.runtime_s, "inputs": [{"path": p, "sha256": research.sha(b), "bytes": len(b)} for p, b in inputs.items()],
               "outputs": [], "missing": [p for p in outs if p not in found]}
        d.mkdir(parents=True, exist_ok=True)
        (d / "code.py").write_text(code)
        for kind, files in (("inputs", inputs), ("outputs", found)):
            for p, b in files.items():
                t = d / kind / p
                t.parent.mkdir(parents=True, exist_ok=True)
                t.write_bytes(b)
        limits = self._research_limits()
        for p, b in found.items():
            entry = {"path": p, "sha256": research.sha(b), "bytes": len(b), "kept": False}
            if complete:
                try:
                    research.write(self.run_dir(), p, b, limits, {"via": "run_python", "round": round_of(self.path), "call": call})
                    entry["kept"] = True
                except research.ResearchError as exc:
                    entry["not_kept"] = str(exc)
            else:
                entry["not_kept"] = "the experiment did not complete: its outputs are kept in its record only"
            rec["outputs"].append(entry)
        (d / "record.json").write_text(json.dumps(rec, indent=1))
        for dirpath, dirnames, filenames in os.walk(d, topdown=False):
            for f in filenames:
                os.chmod(os.path.join(dirpath, f), 0o444)
            os.chmod(dirpath, 0o555)
        return rec

    MAX_LABEL_ROWS = 1_000_000  # inputs one run_python call may have labelled
    MAX_LABEL_ROWS_INLINE = 20_000  # of them, given in the call itself (more: a py/<name>.npy)

    def _label_inputs(self, label_inputs, folder, setting: str) -> tuple[np.ndarray, np.ndarray]:
        """The inputs a free round's run_python call asks labels for, and their labels (the model folder's
        task.label, computed here, outside the sandbox: the agent gets labels as data and never the code that
        makes them). The inputs are rows, one per input, of one number per position: tokens, or real numbers on
        real inputs; given in the call, or as the path of a .npy of the Python workspace."""
        import numpy as np

        if not self.free():
            raise ToolError("label_inputs is not an argument of run_python in this session")
        space = folder.input_space(setting)
        real = folder.task.ENCODING == "real"
        if isinstance(label_inputs, str):
            rel = label_inputs[len(PY_DIR) + 1:] if label_inputs.startswith(PY_DIR + "/") else None
            if rel is None or not rel.endswith(".npy") or not self._python_enabled() or rel not in self.state["py_files"]:
                raise ToolError("label_inputs, as a path, is a .npy file of your Python workspace: py/<name>.npy")
            p = self.path / PY_DIR / rel
            if p.is_symlink() or not p.is_file():
                raise ToolError(f"no file {label_inputs} in your Python workspace")
            try:
                x = np.load(p, allow_pickle=False)
            except Exception as exc:
                raise ToolError(f"{label_inputs} is not an array numpy can load without pickle ({type(exc).__name__})")
        elif isinstance(label_inputs, list):
            if len(label_inputs) > self.MAX_LABEL_ROWS_INLINE:
                raise ToolError(f"label_inputs in a call holds at most {self.MAX_LABEL_ROWS_INLINE:,} rows: save more as "
                                "py/<name>.npy and give that path")
            try:
                x = np.array(label_inputs)
            except (ValueError, TypeError, OverflowError):
                x = None
            if x is None or x.dtype.kind not in "iuf":  # a row of another length, text, a nested list
                raise ToolError("label_inputs must be rows of numbers, one row per input and one number per position")
        else:
            raise ToolError("label_inputs is a list of rows (one per input) or the path of a py/<name>.npy holding them")
        if x.ndim != 2 or x.shape[1] != len(space) or not (0 < x.shape[0] <= self.MAX_LABEL_ROWS):
            raise ToolError(f"label_inputs must be 1 to {self.MAX_LABEL_ROWS:,} rows of {len(space)} numbers (one per position); "
                            f"this has shape {tuple(x.shape)}")
        if x.dtype.kind not in "iuf" or (x.dtype.kind == "f" and not np.isfinite(x).all()):
            raise ToolError("label_inputs must hold finite numbers")
        if real:
            x = x.astype(np.float64)
        else:
            if x.dtype.kind == "f" and not (x == np.floor(x)).all():
                raise ToolError("label_inputs must hold whole numbers: one token per position")
            x = x.astype(np.int64)
            if (x < 0).any() or (x >= np.array(space)[None, :]).any():
                raise ToolError("label_inputs holds a token outside the input space (info[\"input_space\"] gives the number of "
                                "tokens at each position)")
        try:
            y = np.asarray(folder.task.label(x, folder.sizes(setting)))
        except Exception as exc:  # the model folder's own code: its message may say what the label is
            raise ToolError(f"these inputs could not be labelled ({type(exc).__name__})")
        if y.shape != (x.shape[0],):
            raise ToolError("these inputs could not be labelled")
        return x, y.astype(np.int64)

    def run_python(self, code: str, network: str, save_as: str | None = None, files: list | None = None,
                   outputs: list | None = None, label_inputs=None) -> dict:
        t0 = time.monotonic()
        args = {"code": code, "network": network}
        if save_as is not None:
            args["save_as"] = save_as
        for k_, v_ in (("files", files), ("outputs", outputs)):
            if v_ is not None:
                args[k_] = v_
        if label_inputs is not None:  # the log keeps how many rows, not the rows
            args["label_inputs"] = (label_inputs if isinstance(label_inputs, str) else
                                    f"{len(label_inputs)} rows" if isinstance(label_inputs, list) else "?")
        try:
            left = self._time_for_call()
            if not isinstance(code, str) or len(code) > MAX_SOURCE:
                raise ToolError("code must be a string")
            self._network(network)
            python = self._python_enabled()
            phased = bool(self.phase())
            inputs, outs = self._declared(files, outputs) if phased else ({}, [])
            if save_as is not None:
                if not python:
                    raise ToolError("this session has no Python workspace")
                if not isinstance(save_as, str) or not PY_MODULE.match(save_as):
                    raise ToolError("save_as must be py/<name>.py, the name an identifier")
                files, rel, size = self.state["py_files"], save_as[len("py/"):], len(code.encode())
                total = sum(f["bytes"] for r, f in files.items() if r != rel) + size
                if total > self.state["py_limits"]["mb"] * MIB or len(set(files) | {rel}) > self.state["py_limits"]["files"]:
                    raise ToolError(f"{save_as} would take the Python workspace over its limit "
                                    f"({self.state['py_limits']['mb']:g} MB, {self.state['py_limits']['files']} files)")
            self._spend("run_python")
            call = self.state["used"]["run_python"]
            saved = Path("python") / f"{call:03d}.py"
            (self.path / saved).parent.mkdir(exist_ok=True)
            (self.path / saved).write_text(code)  # kept before it runs, whole (the log keeps the first 2,000 characters)
            if save_as is not None:  # the module is in the workspace before the code runs
                rel = save_as[len("py/"):]
                (self.path / PY_DIR).mkdir(exist_ok=True)
                (self.path / PY_DIR / rel).write_text(code)
                self.state["py_files"][rel] = {"bytes": len(code.encode()), "sha256": _sha(code.encode()),
                                               "saved_round": round_of(self.path), "saved_call": call}
                self._save()
            from ..model_folder import load_model_folder
            from ..run_config import resolve
            from ..zoo import load_weights, network_entry

            folder = load_model_folder(resolve(self.state["model"]))
            entry = network_entry(folder, network)
            weights = load_weights(folder, network)
            info = {"sizes": folder.sizes(entry["setting"]), "input_space": folder.input_space(entry["setting"])}
            labelled = None
            if label_inputs is not None:
                labelled = self._label_inputs(label_inputs, folder, entry["setting"])
            lim = self.state["limits"]
            limit = float(lim["time_limit_s"]) if left is None else min(float(lim["time_limit_s"]), left)
            limits = Limits.from_config({"time_limit_s": limit, "memory_limit_mb": lim["memory_limit_mb"],
                                         "max_proof_mb": lim["max_proof_mb"], "threads_per_recipe": lim["threads_per_recipe"]})
            input_dirs = sorted({str(Path(p).parent) for p in inputs if p.endswith(".py")})
            recipe = (WRAPPER.replace("@@CODE@@", repr(code)).replace("@@OUTPUTS@@", repr(outs))
                      .replace("@@INPUT_DIRS@@", repr(input_dirs)).replace("@@LABELLED@@", repr(labelled is not None)))
            placed = dict(inputs)  # what is put in the folder: the declared research files, and the labelled inputs
            if labelled is not None:
                import numpy as np

                for name_, arr in zip(LABEL_FILES, labelled):
                    buf_ = io.BytesIO()
                    np.save(buf_, arr, allow_pickle=False)
                    placed[name_] = buf_.getvalue()
            from ..sandbox import choose, protected_paths

            sb = choose({"sandbox": self.state["sandbox"], "sandbox_image": "auto-research-compact-proof-sandbox:1"},
                        protected_paths(None, folder, self.path.parent))
            kept = {}

            def collect(root):
                try:
                    kept.update(self._collect_python(root, call))
                except Exception as exc:  # the call's answer must come back whatever this does
                    kept["not_kept"] = [f"the workspace could not be updated ({exc}); it stays as it was"]

            found: dict[str, bytes] = {}

            def collect_outputs(root):  # the declared outputs only, plain files, read with no help from the program
                try:
                    have = research._files(root)
                    for p in outs:
                        f = have.get(p[len(research.PREFIX) + 1:])
                        if f is not None and f.stat().st_size <= self._research_limits()["mb"] * MIB:
                            found[p] = f.read_bytes()
                except Exception:  # the call's answer must come back whatever this does
                    pass

            if python:
                (self.path / PY_DIR).mkdir(exist_ok=True)
            ex = run_recipe(recipe, folder.source(), weights, info, 0.0, limits, self.state["sandbox_dir"], sandbox=sb,
                            helpers=RUN_PYTHON_HELPERS, workspace=(self.path / PY_DIR) if python else None,
                            collect=collect if python else None, inputs=placed or None,
                            outputs=research.PREFIX if phased else None, collect_outputs=collect_outputs if phased else None)
            raised = ex.proof.get("raised") if ex.status == "ok" and isinstance(ex.proof, dict) else None
            note = None
            if ex.status == "ok" and isinstance(ex.proof, dict):
                output = str(ex.proof.get("stdout", ""))
            elif ex.status == "timeout" and limit < float(lim["time_limit_s"]):
                output = note = f"(timeout) stopped: it ran past the {limit:.0f} s this session had left"
            else:
                output = f"({ex.status}) {ex.error or ''}"
            out = {"status": ex.status, "output": output[-MAX_TEXT:], "runtime_s": ex.runtime_s}
            if phased:
                out["python"] = {"ok": ex.status == "ok" and raised is None, "raised": raised}
                rec = self._experiment(call, code, network, inputs, outs, found, ex, raised, note)
                out["experiment"] = {"status": rec["status"], "complete": rec["complete"],
                                     "record": f"round {rec['round']}, run_python call {call}",
                                     "outputs": [{k_: v_ for k_, v_ in o.items() if k_ != "sha256"} | {"sha256": o["sha256"][:16]}
                                                 for o in rec["outputs"]],
                                     "missing": rec["missing"]}
            if save_as is not None and save_as not in kept.get("removed", []) and self.state["py_files"].get(save_as[3:]):
                kept["saved"] = [f"{save_as} ({len(code.encode()):,} bytes, before the code ran)"] + [
                    s for s in kept.get("saved", []) if not s.startswith(save_as + " ")]
            if kept:
                out["py"] = kept
            if labelled is not None:  # how many inputs were labelled for this call
                out["labelled"] = {"rows": int(labelled[0].shape[0]), "in_scope": ["label_inputs", "labels"]}
            out["remaining"] = self.remaining()
            logged = {"status": ex.status, "saved": str(saved), "output": output[:500]}
            if kept:
                logged["py"] = kept
            if labelled is not None:
                logged["labelled"] = int(labelled[0].shape[0])
            if phased:
                logged["experiment"] = {"status": out["experiment"]["status"], "outputs": [o["path"] for o in out["experiment"]["outputs"] if o["kept"]]}
            self._log("run_python", args, logged, time.monotonic() - t0)
            return out
        except ToolError as exc:
            self._log("run_python", args, {"error": str(exc)}, time.monotonic() - t0)
            raise

    MAX_READ_LINES = 400

    def read_file(self, path: str, start: int = 1, lines: int = 200) -> dict:
        """A module of the workspace, or a file of the Lean project that the run's surface shows, by line range."""
        t0 = time.monotonic()
        args = {"path": path, "start": start, "lines": lines}
        try:
            self._time_for_call()
            if isinstance(path, str) and MODULE_PATH.match(path):  # a module of the agent's own workspace
                p = self.workspace / path
                if p.is_symlink() or not p.is_file():
                    raise ToolError(f"no module {path} in your workspace")
            elif isinstance(path, str) and path.startswith("drafts/") and MODULE_PATH.match(path[len("drafts/"):]):
                p = self.path / path  # a draft set apart, its path held by a carried module
                if p.is_symlink() or not p.is_file():
                    raise ToolError(f"no draft {path}")
            elif isinstance(path, str) and path in (self.state.get("guide") or []):
                p = self.path / path  # a file a free run gives the agent to read (the checker contract)
                if p.is_symlink() or not p.is_file():
                    raise ToolError(f"no file {path}")
            elif isinstance(path, str) and path.startswith(record.PREFIX) and (self.state.get("role") or {}).get("record"):
                # the run's record, for a session that reviews the run (core.open_lane.record): read-only
                p = record.served(self.run_dir(), round_of(self.path) or 0, path)
                if p is None:
                    raise ToolError(f"no file {path} in the run's record (the prompt lists the files there are)")
                return self._read_lines(path, p.read_text(encoding="utf-8", errors="replace"), start, lines, args, t0)
            elif isinstance(path, str) and path.startswith(research.PREFIX + "/") and self.phase():
                try:
                    data = research.read_bytes(self.run_dir(), path)
                except research.ResearchError as exc:
                    raise ToolError(str(exc))
                try:
                    text_ = data.decode("utf-8")
                except UnicodeDecodeError:
                    raise ToolError(f"{path} is not text ({len(data):,} bytes): load it in run_python, declared in files") from None
                return self._read_lines(path, text_, start, lines, args, t0)
            elif isinstance(path, str) and path.startswith(PY_DIR + "/") and self._python_enabled():
                rel = path[len(PY_DIR) + 1:]
                if rel not in self.state["py_files"]:
                    raise ToolError(f"no file {path} in your Python workspace")
                p = self.path / PY_DIR / rel
                if p.is_symlink() or not p.is_file():
                    raise ToolError(f"no file {path} in your Python workspace")
                try:
                    p.read_bytes().decode("utf-8")
                except UnicodeDecodeError:
                    raise ToolError(f"{path} is not text ({p.stat().st_size:,} bytes): load it in run_python") from None
            elif isinstance(path, str) and any(path.startswith(lib["prefix"]) for lib in self.libraries()):
                # a file of a library the run offers, as the library serves it (its index without what it leaves out)
                whole = libraries.served_text(self.libraries(), self.lean_project, path)
                if whole is None:
                    raise ToolError(f"no file {path} in the libraries this run offers (search_library with `library` shows "
                                    "the paths there are)")
                return self._read_lines(path, whole, start, lines, args, t0)
            else:
                surface = self.surface()
                p = surfaces.served(surface, self.lean_project, path)
                if p is None:
                    raise ToolError("path must be a module of your workspace (Candidate/<Name>.lean), a draft set apart "
                                    "(drafts/Candidate/<Name>.lean), a file of your Python workspace (py/...) or one of "
                                    "the files of the Lean project that this run offers: " + ", ".join(surfaces.names(surface))
                                    + "".join(f"; or {g}" for g in self.state.get("guide") or [])
                                    + "".join(f"; or a file of {lib['title']} ({lib['prefix']}...)" for lib in self.libraries()))
                if p.is_symlink() or not p.is_file():
                    raise ToolError(f"no file {path} in the Lean project")
            return self._read_lines(path, p.read_text(), start, lines, args, t0)
        except ToolError as exc:
            self._log("read_file", args, {"error": str(exc)}, time.monotonic() - t0)
            raise

    def _read_lines(self, path: str, whole: str, start, lines, args: dict, t0: float) -> dict:
        all_lines = whole.splitlines()
        start = max(1, int(start or 1))
        n = max(1, min(int(lines or 200), self.MAX_READ_LINES))
        chunk = all_lines[start - 1:start - 1 + n]
        text = "\n".join(f"{start + i}: {ln}" for i, ln in enumerate(chunk))
        out = {"path": path, "total_lines": len(all_lines), "start": start, "end": start + len(chunk) - 1,
               "text": text[:MAX_TEXT], "truncated": len(chunk) < len(all_lines) - start + 1 or len(text) > MAX_TEXT,
               "remaining": self.remaining()}
        self._log("read_file", args, {"lines": len(chunk)}, time.monotonic() - t0)
        return out

    def research_write(self, path: str, text: str) -> dict:
        """Write a text file of the run's research folder (core.open_lane.research)."""
        t0 = time.monotonic()
        args = {"path": path, "text": text}
        try:
            self._time_for_call()
            if not isinstance(text, str):
                raise ToolError("text must be a string")
            data = text.encode("utf-8")
            n = len(list((self.path / "research_writes").glob("*"))) if (self.path / "research_writes").is_dir() else 0
            try:
                entry = research.write(self.run_dir(), path, data, self._research_limits(),
                                       {"via": "research_write", "round": round_of(self.path), "phase": self.phase(), "write": n})
            except research.ResearchError as exc:
                raise ToolError(str(exc))
            kept = self.path / "research_writes" / f"{n:03d}"  # every version, as written, for the record
            kept.mkdir(parents=True, exist_ok=True)
            (kept / "path.txt").write_text(path)
            (kept / "text").write_bytes(data)
            out = {"path": path, "bytes": entry["bytes"], "sha256": entry["sha256"][:16], "remaining": self.remaining()}
            if research.CANDIDATE.match(path) or path == research.SHORTLIST:
                out["note"] = "Saved as your account: nothing in the research folder is checked or counted."
            self._log("research_write", args, {"bytes": entry["bytes"], "sha256": entry["sha256"][:16]}, time.monotonic() - t0)
            return out
        except ToolError as exc:
            self._log("research_write", args, {"error": str(exc)}, time.monotonic() - t0)
            raise

    def research_list(self, prefix: str = research.PREFIX) -> dict:
        """The files of the run's research folder under a prefix, with their sizes and the round that last wrote each."""
        t0 = time.monotonic()
        args = {"prefix": prefix}
        try:
            self._time_for_call()
            try:
                files = research.listing(self.run_dir(), prefix)
            except research.ResearchError as exc:
                raise ToolError(str(exc))
            total, count = research.usage(self.run_dir())
            lim = self._research_limits()
            out = {"files": files[:500], "truncated": len(files) > 500,
                   "folder": f"{total:,} bytes in {count} files of {lim['mb']:g} MB and {lim['files']} files",
                   "remaining": self.remaining()}
            self._log("research_list", args, {"files": len(files)}, time.monotonic() - t0)
            return out
        except ToolError as exc:
            self._log("research_list", args, {"error": str(exc)}, time.monotonic() - t0)
            raise

    def search_library(self, query: str, max_results: int = 40, library: str | None = None, under: str | None = None) -> dict:
        """The lines that match, in the files of the Lean project that the run's surface shows; with `library`, in
        a whole library of general mathematics that the run offers (core.open_lane.libraries)."""
        t0 = time.monotonic()
        args = {"query": query, "max_results": max_results}
        if library is not None or under is not None:
            args.update(library=library, under=under)
        try:
            self._time_for_call()
            if not isinstance(query, str) or not query.strip():
                raise ToolError("query must be a non-empty string (a regular expression)")
            try:
                rx = re.compile(query)
            except re.error as exc:
                raise ToolError(f"not a regular expression: {exc}")
            n = max(1, min(int(max_results or 40), 200))
            if library is None and under is not None:
                raise ToolError("under goes with library: it names a folder of a library this run offers")
            if library is not None:
                try:
                    lib = libraries.named(self.libraries(), library)
                    left = self.seconds_left()
                    found = libraries.search(lib, self.lean_project, rx, n, under,
                                             seconds=libraries.SEARCH_SECONDS if left is None else max(1.0, min(libraries.SEARCH_SECONDS, left)))
                except libraries.LibraryError as exc:
                    raise ToolError(str(exc))
                text = "\n".join(found["hits"]) if found["hits"] else "(no match)"
                out = {"library": lib["name"], "matches": len(found["hits"]), "total": found["total"],
                       "declarations": found["declarations"], "files_searched": found["files_searched"],
                       "text": text[:MAX_TEXT], "truncated": found["total"] > len(found["hits"]) or len(text) > MAX_TEXT,
                       "remaining": self.remaining()}
                if found["stopped"]:
                    out["stopped"] = (f"the search was stopped after {found['files_searched']:,} files: it took too long. "
                                      "Simplify the expression or give `under`.")
                elif out["truncated"]:
                    out["note"] = (f"{found['total']:,} lines match; {len(found['hits'])} are shown, declarations first. A "
                                   "narrower expression or `under` shows the rest.")
                self._log("search_library", args, {"library": lib["name"], "matches": len(found["hits"]), "total": found["total"]},
                          time.monotonic() - t0)
                return out
            hits = []
            for rel, f in surfaces.listing(self.surface(), self.lean_project):
                if not rel.endswith((".lean", ".md", ".txt")):
                    continue
                try:
                    lines = f.read_text().splitlines()
                except (OSError, UnicodeDecodeError):
                    continue
                for i, line in enumerate(lines, 1):
                    if rx.search(line):
                        hits.append(f"{rel}:{i}: {line.rstrip()[:240]}")
                        if len(hits) >= n:
                            break
                if len(hits) >= n:
                    break
            text = "\n".join(hits) if hits else "(no match)"
            out = {"matches": len(hits), "text": text[:MAX_TEXT], "truncated": len(hits) >= n, "remaining": self.remaining()}
            self._log("search_library", args, {"matches": len(hits)}, time.monotonic() - t0)
            return out
        except ToolError as exc:
            self._log("search_library", args, {"error": str(exc)}, time.monotonic() - t0)
            raise

    SCORED_COMPILED = ("checker", "sound", "certificate", "plan")

    def _run_submission(self, kind: str, claimed_count, theorem, scored) -> tuple[dict | None, int | None, str | None]:
        """A submission in a session whose checker the service runs (open_lane.instance compiled), as the manifest
        gets it: the scored block with `run: compiled`, and no claimed count and no theorem for a proof (the
        service takes the soundness theorem and claims nothing); a lemma keeps its theorem, and a claimed count
        only where the agent gave one (it then names a protected module the lemma's modules import)."""
        if kind == "auxiliary":
            if not isinstance(theorem, str) or not theorem.startswith("Candidate."):
                raise ToolError("theorem must be the full name of your lemma, under Candidate.")
            if scored is not None:
                raise ToolError("a lemma (kind auxiliary) has no scored block")
            return None, claimed_count, theorem
        if not isinstance(scored, dict) or not all(isinstance(scored.get(key), str) for key in ("checker", "sound")):
            raise ToolError("a submission names your checker and its soundness theorem: scored {checker, sound, certificate, "
                            "plan} (kind auxiliary takes a lemma)")
        claim = self._claim(scored)
        scored = {key: value for key, value in scored.items() if key != "claim"}
        extra = sorted(set(scored) - set(self.SCORED_COMPILED) - {"run"})
        if extra:
            raise ToolError(f"scored does not take {extra} in this run: the service runs your checker itself, so there is no "
                            "instance theorem and no claimed bill. scored is {checker, sound, certificate, plan}")
        if scored.get("run", workflow.COMPILED) != workflow.COMPILED:
            raise ToolError("in this run the service runs the checker: leave scored.run out")
        if theorem is not None and theorem != scored["sound"]:
            raise ToolError("in this run a submission's theorem is its soundness theorem (scored.sound): leave `theorem` out; "
                            "a lemma is submitted with kind auxiliary")
        return {**scored, "run": workflow.COMPILED, **({"claim": "wrong"} if claim == "wrong" else {})}, claimed_count, None

    def _claim(self, scored: dict) -> str:
        """Which inputs a scored submission of this session counts: correct ones (`right`), or wrong ones (`wrong`,
        the Lean service's policy v24) in a session of an agent that proves inputs wrong (core.open_lane.roles): every
        scored submission of a wrongness round, and the supervisor's where its scored block says so."""
        allowed = (self.state.get("role") or {}).get("claim")
        asked = scored.get("claim")
        if asked not in (None, "right", "wrong"):
            raise ToolError("scored.claim is \"wrong\" for a proof of wrong inputs, or is left out")
        if allowed == "wrong":
            if asked == "right":
                raise ToolError("this session takes proofs of wrong inputs: leave scored.claim out")
            return "wrong"
        if asked == "wrong" and allowed != "either":
            raise ToolError("this session takes proofs of correct inputs: there is no scored.claim here")
        return asked or "right"

    def submit_candidate(self, network: str, claimed_count: int | None = None, theorem: str | None = None,
                         modules: list | None = None, scored: dict | None = None, kind: str = "performance",
                         candidate_id: str | None = None, question: str | None = None) -> dict:
        t0 = time.monotonic()
        args = {"network": network, "claimed_count": claimed_count, "theorem": theorem, "modules": modules, "scored": scored, "kind": kind}
        args.update({k_: v_ for k_, v_ in (("candidate_id", candidate_id), ("question", question)) if v_ is not None})
        probe, outcome = None, "infrastructure_error"
        try:
            left = self._time_for_call()
            self._network(network)
            proof = "a checker with its soundness proof" if self.compiled else "a proof of Target"
            if kind not in ("performance", "auxiliary"):
                raise ToolError(f"kind must be performance ({proof}) or auxiliary (a lemma)")
            discovery = self.phase() == workflow.DISCOVERY
            if discovery and kind != "auxiliary":
                raise ToolError("the discovery phase takes lemmas only (kind auxiliary), within its Lean allowance: "
                                + ("checkers are" if self.compiled else "proofs of Target are")
                                + " submitted in the formalization phase")
            if not isinstance(modules, list) or not modules or not all(isinstance(m, str) and MODULE_PATH.match(m) for m in modules):
                raise ToolError("modules must be a list of Candidate/<Name>.lean paths saved with lean_check")
            for m in modules:
                if not (self.workspace / m).is_file():
                    raise ToolError(f"{m} is not in the workspace; save it with lean_check first")
            if self.compiled:
                scored, claimed_count, theorem = self._run_submission(kind, claimed_count, theorem, scored)
            elif not isinstance(theorem, str) or not theorem.startswith("Candidate."):
                raise ToolError("theorem must be the full name of the theorem proving Target, under Candidate.")
            if claimed_count is not None and (isinstance(claimed_count, bool) or not isinstance(claimed_count, int) or claimed_count < 0):
                raise ToolError("claimed_count must be a natural number")
            stage, lock = self.state.get("stage") or {}, self._lock()
            if stage.get("name") == "seed_check":
                if kind != "performance" or not isinstance(scored, dict):
                    raise ToolError("the seed check takes scored proofs only: a performance submission with a scored block")
                for key in ("checker", "sound"):
                    if scored.get(key) != lock[key]:
                        raise ToolError(f"scored.{key} must be {lock[key]}: the seed check runs the locked checker")
            elif stage.get("name") in ("scaling", "cost") and kind != "auxiliary":
                raise ToolError("this session takes lemmas only (kind auxiliary): the proof rounds are over")
            elif stage.get("name") == "code_review":
                raise ToolError("this session reads the checker and answers: it takes no submission")
            tag = self._candidate(candidate_id, question, required=discovery) if self.phase() else {}
            applied = self._apply_lock(network, claimed_count or 0, (scored or {}).get("certificate") if isinstance(scored, dict) else None,
                                       (scored or {}).get("plan") if isinstance(scored, dict) else None)
            if lock:  # the locked modules always go along, so the constants the manifest names are the locked ones
                modules = list(dict.fromkeys(list(modules) + list(lock["modules"])))
            modules = self.with_imports(modules)
            for m in modules:
                refused = self._refused_imports(m, (self.workspace / m).read_text()) if (self.workspace / m).is_file() else None
                if refused:
                    raise ToolError(f"{refused}. Nothing was submitted.")
            self._check_budget("submit_candidate")
            if discovery:
                probe = self._probe("auxiliary", SUBMIT_TIMEOUT_S if left is None else min(SUBMIT_TIMEOUT_S, left), {**tag, "theorem": theorem})
            self._spend("submit_candidate")
            n = len(list((self.path / "submissions").glob("*"))) if (self.path / "submissions").is_dir() else 0
            cdir = self.path / "submissions" / f"{n:03d}"
            (cdir / "Candidate").mkdir(parents=True)
            for m in modules:
                dst = cdir / m
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((self.workspace / m).read_bytes())
            manifest = {"schema": "open-lane-candidate-v1", "candidate_id": f"{self.path.parent.name}-s{n:03d}", "kind": kind,
                        "model": self.state["model"], "network": network, "claimed_count": claimed_count,
                        "theorem": theorem, "modules": modules}
            # a proof whose checker the service runs claims no count and names no theorem but its soundness theorem
            manifest["network_as"] = neutral.alias_of(network, self.state.get("neutral"))  # None in a run with real names
            manifest = {key: value for key, value in manifest.items() if value is not None}
            if scored is not None:
                manifest["scored"] = scored
            (cdir / "manifest.json").write_text(json.dumps(manifest, indent=1))
            if self.phase():  # the pipeline's own note, beside the manifest (whose schema is the service's)
                (cdir / "research.json").write_text(json.dumps({"phase": self.phase(), **tag}, indent=1))
            # hardened: Landlock where it exists, else process mode, which the receipt records as weak
            limit = SUBMIT_TIMEOUT_S if left is None else min(SUBMIT_TIMEOUT_S, left)
            deadline = None
            if probe is not None:
                limit = min(limit, probe["reserved_s"])
                deadline = time.monotonic() + probe["reserved_s"]
            receipt = self._service(["submit", str(cdir)], limit)
            if "status" not in receipt:
                receipt = {"status": "error", "reason": receipt.get("error", "no receipt")}
            if receipt.get("status") == "timeout" and "reason" not in receipt:
                receipt["reason"] = (f"the service did not answer within the {limit:.0f} s left of the discovery phase's Lean allowance"
                                     if probe is not None and limit == probe["reserved_s"] else
                                     f"the service did not answer within the {limit:.0f} s this session had left"
                                     if limit < SUBMIT_TIMEOUT_S else receipt.get("error"))
            outcome = {"accepted": "accepted", "rejected": "rejected", "timeout": "timeout"}.get(receipt.get("status"), "infrastructure_error")
            receipt["submission"] = n
            (cdir / "receipt.json").write_text(json.dumps(receipt, indent=1))
            if applied:
                # the locked modules as they went to the service: the lock's text, renamed for this network. The
                # receipt carries the hash of every module the service compiled, so it says the same.
                import hashlib

                from .lock import renamed

                unasked = None
                seen = (receipt.get("digests") or {}).get("modules") or {}
                expected = {rel: renamed(text, applied["renames"]) for rel, text in lock["modules"].items()}
                applied["intact"] = all((cdir / rel).is_file() and (cdir / rel).read_text() == text for rel, text in expected.items())
                applied["in_receipt"] = bool(seen) and all(
                    seen.get(module_name(rel)) == hashlib.sha256(text.encode()).hexdigest() for rel, text in expected.items())
                (cdir / "lock.json").write_text(json.dumps(applied, indent=1))
                if under_lock(stage.get("name"), receipt):
                    # the checker this proof (or lemma) was accepted with, read by Lean from the modules the service
                    # has just compiled: is it the locked one? Asked now, before the session does anything else.
                    from .lock import same_checker

                    late = self.seconds_left()
                    try:
                        if late is not None and late < LATE_QUESTION_S:
                            check = {"verified": None, "why": "this session's time ran out before it could be asked"}
                        else:
                            check = same_checker(lock, cdir, self.lean_project, scored=stage["name"] == "seed_check",
                                                 timeout_s=offered.inspect.TIMEOUT_S if late is None else min(offered.inspect.TIMEOUT_S, late))
                    except Exception as exc:  # the receipt is saved and must reach the agent whatever this question does
                        check = {"verified": None, "why": f"the question failed: {exc!r}"}
                    if check["verified"] is None:  # Lean could not be asked: nothing is recorded, the round asks again
                        unasked = check["why"]
                    else:
                        applied.update(verified=check["verified"], why=check["why"], fingerprints=check.get("fingerprints"),
                                       constants=check.get("constants"))
                        tmp = cdir / "lock.json.tmp"
                        tmp.write_text(json.dumps(applied, indent=1))
                        tmp.replace(cdir / "lock.json")
            out = {k: receipt.get(k) for k in ("status", "reason", "claim_kind", "certified_count", "domain_size", "claimed_count",
                                                "network", "statement", "axioms", "score_eligible", "execution_assurance", "scoring", "seconds")}
            if receipt.get("claim") == "wrong":  # the count is of inputs the network answers wrongly
                out["claim"] = "wrong"
            if self.compiled and "claimed_count" in out and out["claimed_count"] is None:
                del out["claimed_count"]  # nothing was claimed: the count is the run's (certified_count)
            if receipt.get("run"):  # who ran the checker on the network: the kernel, or the service with compiled code
                out["run"] = receipt["run"]
            out = _shortened(out, self.run_dir())  # the receipt itself stays as the service wrote it
            out["submission"] = n
            out["modules"] = modules
            scoring_ = receipt.get("scoring") if isinstance(receipt.get("scoring"), dict) else {}
            if receipt.get("status") == "accepted" and scoring_.get("status") == "scored":
                wrong = receipt.get("claim") == "wrong"
                ev_ = self.state.get("evaluator") if isinstance(self.state.get("evaluator"), dict) else {}
                # the arithmetic is the session's own claim's: a supervisor's proof of the other kind gets none
                sums = self._arithmetic(receipt.get("certified_count"), scoring_.get("length")) \
                    if wrong == (ev_.get("claim") == "wrong") else None
                if sums is not None:  # a free round: what the receipt comes to under the run's score
                    out["arithmetic"] = sums
                    if sums.get("improves"):  # the finishing cost a later submission of this session has to beat
                        self.state["evaluator"]["best_F"] = sums["finishing_cost"]
                        self._save()
                if self.free() and kind == "performance":
                    # which inputs this proof certifies (or proves wrong), as the agent's code says it
                    # (core.open_lane.covered): kept with the proof as it stands now, checked after the proof
                    # rounds, never part of a score
                    from . import covered

                    kept = covered.save_with(self.path / PY_DIR, cdir, wrong=bool(wrong))
                    name, fn = covered.name_of(bool(wrong)), covered.function_of(bool(wrong))
                    out["covered_wrong" if wrong else "covered"] = (
                        f"py/{name} was saved with this proof, as it stands now." if kept["saved"] else
                        f"Nothing was saved with this proof to say which inputs it {'proves wrong' if wrong else 'certifies'} "
                        f"({kept['why']}): py/{name} with {fn}(inputs), as the prompt describes it. Not part of the score.")
            surface = self.surface()
            if offered.applies(surface) and receipt.get("status") == "accepted":
                # does the accepted proof use only what this run offers of the Lean project's library? Asked of
                # Lean now, of the modules the service has just compiled; the records ask again if this fails.
                late = self._late(deadline)
                try:
                    if late is not None and late < LATE_QUESTION_S:
                        raise RuntimeError("this session's time ran out")
                    verdict = offered.ask(surface, self.lean_project, cdir,
                                          timeout_s=offered.inspect.TIMEOUT_S if late is None else min(offered.inspect.TIMEOUT_S, late))
                    out["offered"] = {"clean": verdict["clean"], "note": offered.note(verdict)}
                except Exception as exc:  # the receipt is saved and must reach the agent whatever this question does
                    out["offered"] = {"clean": None, "note": "This submission was accepted. Whether it uses only what this run "
                                                               f"offers could not be asked now ({exc}); it is asked again when "
                                                               "this session ends."}
            if applied and "verified" in applied:
                counts = applied["verified"] and applied["intact"]
                why = (applied["why"] or "the locked modules did not reach the service unchanged") + "."
                if stage["name"] == "seed_check":
                    note = ("Lean finds the locked checker in this proof: it counts as a result of the seed check." if counts else
                            "This proof was accepted, but it does not count as a result of the seed check: " + why)
                else:
                    note = (f"Lean finds the locked checker in this submission: {lock['checker']} in a statement of yours is the "
                            "checker that was locked." if counts else
                            f"This lemma was accepted, but {lock['checker']} in it is not shown to be the locked checker: " + why)
                out["locked_checker"] = {"same": counts, "note": note}
            elif applied and unasked:
                out["locked_checker"] = {"same": None, "note": "This submission was accepted. Whether it has the locked checker could "
                                                               f"not be asked now ({unasked}); it is asked again when this session ends."}
            if probe is not None:
                workflow.probe_settle(self.run_dir(), probe, time.monotonic() - t0, outcome, {"submission": n})
                probe = None
                out["discovery_check"] = {"outcome": outcome, "candidate_id": tag["candidate_id"],
                                          "note": "Accepted: the service proved exactly the statement in the receipt, a lemma "
                                                  "with no count and no score." if outcome == "accepted" else
                                                  "Not accepted: the reason is above."}
            out["remaining"] = self.remaining()
            scoring = receipt.get("scoring") or {}
            logged = {"status": receipt.get("status"), "scoring": scoring.get("status"),
                      "reason": (receipt.get("reason") or scoring.get("reason") or "")[:300],
                      "length": scoring.get("length"), "certified": receipt.get("certified_count")}
            if "locked_checker" in out:
                logged["locked_checker"] = out["locked_checker"]["same"]
            if "offered" in out:
                logged["offered"] = out["offered"]["clean"]
            if tag:
                logged.update(tag)
            self._log("submit_candidate", args, logged, time.monotonic() - t0)
            return out
        except ToolError as exc:
            self._log("submit_candidate", args, {"error": str(exc)}, time.monotonic() - t0)
            raise
        finally:
            if probe is not None:  # an error, or the session being stopped: settled as it stands
                workflow.probe_settle(self.run_dir(), probe, time.monotonic() - t0, outcome)

    CONTEXT_FILE = "context.jsonl"

    def log_context(self, entry: dict) -> None:
        """Append the verdict on one run of Claude Code for this session (core.open_lane.backends), or of another
        backend's model, which names itself in `by` (openai_backend.py, codex_backend.py): `verified`
        True, False (a model swap, a tool, server, skill, slash command or memory folder beyond the run's, or no
        report of what the CLI loaded), or None (the CLI ended before it started a session). Append-only."""
        with open(self.path / self.CONTEXT_FILE, "a") as f:
            f.write(json.dumps({"at": time.strftime("%Y-%m-%dT%H:%M:%S%z"), **entry}) + "\n")

    def context(self) -> dict | None:
        """The session's context over every run of Claude Code: {"verified": False, "problems": [...]} if any run
        failed its check, {"verified": True, ...} if every run that started a session passed, None for a session
        no run of Claude Code started (the fake backend, a session from before the check)."""
        p = self.path / self.CONTEXT_FILE
        if not p.is_file():
            return None
        runs = [json.loads(line) for line in p.read_text().splitlines() if line.strip()]
        judged = [e for e in runs if e.get("verified") is not None]
        if not judged:
            return None
        problems = [q for e in judged if e["verified"] is not True for q in (e.get("problems") or ["not verified"])]
        by = next((e["by"] for e in reversed(judged) if e.get("by")), None)  # who ran it, where another backend than
        return {"verified": not problems, "problems": problems, "runs": len(judged), **({"by": by} if by else {})}  # Claude Code did

    def run_dir(self) -> Path:
        """The run's folder, for a session at <run>/round_<k>/attempt_<j>/open_lane (else the session's folder)."""
        return self.path.parent.parent.parent if round_of(self.path) is not None else self.path

    def _refused_imports(self, rel: str, source: str) -> str | None:
        """Why a module may not be compiled or submitted in this run: it imports a module of a library that the
        run does not offer, or a file the run's view of that library leaves out (core.open_lane.libraries:
        refused_import). None when every import may stand; the Lean service judges the rest."""
        for name in module_imports(source):
            why = libraries.refused_import(self.libraries(), self.lean_project, name)
            if why:
                return f"{rel} imports {name}, which {why}"
        return None

    def with_imports(self, modules: list[str]) -> list[str]:
        """The modules, and after them every module of the workspace they import, directly or not: the service
        compiles only what a submission lists, and a carried module is in the workspace without being retyped."""
        out, todo = list(modules), list(modules)
        while todo:
            f = self.workspace / todo.pop()
            if f.is_symlink() or not f.is_file():
                continue
            for name in module_imports(f.read_text()):
                rel = module_rel(name)
                if name.startswith("Candidate.") and MODULE_PATH.match(rel) and rel not in out and (self.workspace / rel).is_file():
                    out.append(rel)
                    todo.append(rel)
        return out

    def receipts(self) -> list[dict]:
        out = []
        sub = self.path / "submissions"
        if sub.is_dir():
            for d in sorted(sub.iterdir()):
                p = d / "receipt.json"
                if p.is_file():
                    try:
                        out.append(json.loads(p.read_text()))
                    except ValueError:
                        out.append({"status": "error", "reason": f"unreadable receipt {p}", "submission": int(d.name)})
        return out

    # the tool table -------------------------------------------------------------------------
    TOOLS = {
        "lean_check": {
            "description": "Save a Lean module in your workspace and compile it against the protected modules of a network "
                           "and a claimed count, which the service builds: the claim's (Protected.N_<network>_c<claimed>; "
                           "with a certificate or a plan the name carries their hashes) and the network's "
                           "(Protected.N_<network>, the same graph, weights and task). A module that imports the network's "
                           "module alone is compiled once and stays compiled whatever the claimed count of later calls. "
                           "The answer names the modules (`protected_modules`). Give the module's full `source`, or `edits` to the "
                           "module saved at `path`: each replaces its `old` text, which must occur exactly once, by its "
                           "`new` text, in order (no edits: compile the module as saved). Returns the compiler's messages "
                           "(errors, goals, #eval output). With `checker`, the name of your checker D, a successful compile "
                           "also returns a scoring preview: whether D uses only the counted language (the constants it is "
                           "refused for, if not), its description size against the budget, with its largest "
                           "definitions, and the last-bits test (what the compiled D certifies on the network, with its "
                           "bill, and on copies whose weights differ in their last bits), measured as the score step "
                           "measures them. Each call counts against the compile "
                           "budget. A call is stopped after a compile's limit (the session's prompt says it) unless it "
                           "asks for more with `max_seconds` (at most 3,600), and never runs past the session's time; "
                           "the answer gives the limit that applied (`limit_s`).",
            "schema": {"type": "object", "properties": {
                "path": {"type": "string", "description": "Candidate/<Name>.lean"},
                "source": {"type": "string", "description": "the module's full source (or give edits instead)"},
                "edits": {"type": "array", "description": "instead of source: changes to the module saved at path, in order",
                          "items": {"type": "object", "properties": {"old": {"type": "string"}, "new": {"type": "string"}},
                                    "required": ["old", "new"]}},
                "network": {"type": "string"},
                "claimed_count": {"type": "integer"},
                "certificate": {"type": "array", "items": {}, "description": "optional: numbers (integers, floats or [p, q]) for a scored proof"},
                "checker": {"type": "string", "description": "optional: your checker's name (e.g. Candidate.MyChecker.D), "
                                                             "in this module or one it imports, for a scoring preview"},
                "plan": {"type": "array", "items": {"type": "integer"},
                         "description": "optional: the plan of a planned checker (natural numbers), as the scored block "
                                        "will give it; the protected module then has it as `plan`"},
                "max_seconds": {"type": "integer",
                                "description": "optional: the seconds this compile may take, at most 3,600 (default: "
                                               "a compile's limit, which the prompt says)"}},
                "required": ["path", "network", "claimed_count"]},
        },
        "run_python": {
            "description": "Run Python code in the recipe sandbox with `weights` (a dict of numpy arrays, the network's "
                           "state_dict), `info` (sizes and input_space) and `np` in scope; returns what it printed. "
                           "No network access; the recipe time and memory limits apply. Each call starts in a fresh "
                           "folder, but for py/, your Python workspace: what your code leaves in py/ (code, results "
                           "such as arrays or JSON) is there for your later calls and your next session, and `import "
                           "name` loads py/name.py. `save_as` (py/<name>.py) keeps the code itself there as a module "
                           "before it runs. The answer says what was saved, removed or not kept.",
            "schema": {"type": "object", "properties": {"code": {"type": "string"}, "network": {"type": "string"},
                                                        "save_as": {"type": "string", "description": "optional: py/<name>.py"}},
                       "required": ["code", "network"]},
        },
        "search_library": {
            "description": "Search the files of the Lean project that this run offers (your prompt lists them) with a "
                           "regular expression, matched against each line's text (not against file names or line "
                           "numbers); returns the matching lines as file:line: text. To read a stretch of a file, use "
                           "read_file.",
            "schema": {"type": "object", "properties": {"query": {"type": "string"}, "max_results": {"type": "integer"}},
                       "required": ["query"]},
        },
        "read_file": {
            "description": "Read lines of a module of your workspace (Candidate/<Name>.lean: those you saved with "
                           "lean_check and those carried over from earlier rounds), of a draft set apart "
                           "(drafts/Candidate/<Name>.lean), of a text file of your Python workspace (py/...) or of one of "
                           "the files of the Lean project that this run offers (your prompt lists them; no other file can "
                           "be read). Returns up to 400 numbered lines from `start`.",
            "schema": {"type": "object", "properties": {"path": {"type": "string"}, "start": {"type": "integer"},
                                                        "lines": {"type": "integer"}},
                       "required": ["path"]},
        },
        "submit_candidate": {
            "description": "Submit modules from your workspace to the acceptance service as a proof that the network "
                           "answers at least claimed_count inputs correctly (theorem : Target). Returns the receipt: "
                           "status accepted or rejected with the reason, the axioms, and, with `scored`, the scoring "
                           "block (status scored or refused, the bill and the length). Each call counts against the "
                           "submission budget.",
            "schema": {"type": "object", "properties": {
                "network": {"type": "string"}, "claimed_count": {"type": "integer"},
                "theorem": {"type": "string", "description": "Candidate.<...>.<name> proving Target"},
                "modules": {"type": "array", "items": {"type": "string"},
                            "description": "paths in your workspace (saved with lean_check or carried over); the "
                                           "workspace modules they import are added"},
                "scored": {"type": "object", "description": "optional: {checker, sound, instance, certificate, claimed_bill}, "
                                                          "and plan (natural numbers) for a planned checker D : List Nat → Checker"},
                "kind": {"type": "string", "enum": ["performance", "auxiliary"],
                         "description": "performance (default): theorem proves Target; auxiliary: theorem is a lemma with any statement, accepted with no count and no score, listed to you in later rounds"}},
                "required": ["network", "claimed_count", "theorem", "modules"]},
        },
    }

    def call(self, tool: str, arguments: dict) -> dict:
        tools = self.tools
        if tool not in tools:
            raise ToolError(f"no tool {tool!r}; the tools are {sorted(tools)}")
        if not isinstance(arguments, dict):
            raise ToolError("arguments must be an object")
        fn = getattr(self, tool)
        required = tools[tool]["schema"]["required"]
        missing = [k for k in required if k not in arguments]
        if missing:
            raise ToolError(f"{tool} needs {missing}")
        allowed = set(tools[tool]["schema"]["properties"])
        extra = sorted(set(arguments) - allowed)
        if extra:
            raise ToolError(f"{tool} does not take {extra}")
        names = self.state.get("neutral")
        if names:  # the agent's names (core.open_lane.neutral): its `model` is the run's network, and its path of
            # the worked example the Lean project's; everything a tool answers goes back in its names
            arguments = dict(arguments)
            if "network" in arguments:
                arguments["network"] = neutral.hidden_network(arguments["network"], names)
            if tool == "read_file" and "path" in arguments:
                arguments["path"] = neutral.hidden_path(arguments["path"], names)
        try:
            return neutral.shown_deep(fn(**arguments), names)
        except ToolError as exc:  # a refusal says the time left too, as every answer does
            exc = ToolError(neutral.shown(str(exc), names))
            left = self.seconds_left()
            if left is None or left <= 0:
                raise exc from None
            raise ToolError(f"{exc} ({left:.0f} s of this session left)") from None


def _research_tools() -> dict:
    """The tools of a python_then_lean run's proof rounds (core/open_lane/workflow.py): the five, with a research
    folder (Research/) to write, list and read, run_python's declared inputs and outputs, and the candidate and
    question a discovery Lean call names. The five keep their names and arguments."""
    import copy

    t = copy.deepcopy(Session.TOOLS)
    tag = {"candidate_id": {"type": "string", "description": "the research candidate this call is about (Research/candidates/<id>.json, "
                                                             "given as <id>): required in the discovery phase"},
           "question": {"type": "string", "description": "the specific uncertainty this call settles for the candidate: "
                                                         "required in the discovery phase"}}
    t["lean_check"]["description"] += (" In the discovery phase a call must name candidate_id and question, and counts "
                                       "against the discovery phase's Lean allowance (a total over the phase); a compile "
                                       "is never an acceptance.")
    t["lean_check"]["schema"]["properties"].update(copy.deepcopy(tag))
    t["submit_candidate"]["description"] += (" In the discovery phase only lemmas (kind auxiliary) are taken, naming "
                                             "candidate_id and question, within the discovery phase's Lean allowance. In "
                                             "the formalization phase candidate_id may name the research candidate a "
                                             "proof comes from.")
    t["submit_candidate"]["schema"]["properties"].update(copy.deepcopy(tag))
    t["run_python"]["description"] += (" `files` (paths Research/...) are put in the folder, read-only, at the same "
                                       "paths, and a folder of a .py among them is importable; `outputs` (paths "
                                       "Research/...) are what your code writes at out/Research/..., kept in the research "
                                       "folder when the code completes. Every call is kept as an experiment record (its "
                                       "code, inputs, outputs and status); `python.ok` says whether your code raised.")
    t["run_python"]["schema"]["properties"].update({
        "files": {"type": "array", "items": {"type": "string"}, "description": "optional: research files to read, Research/..."},
        "outputs": {"type": "array", "items": {"type": "string"}, "description": "optional: research files your code writes, at out/Research/..."}})
    t["read_file"]["description"] = t["read_file"]["description"].replace(
        "of a text file of your Python workspace (py/...)", "of a text file of your Python workspace (py/...), of a text "
        "file of the research folder (Research/...)")
    t["research_write"] = {
        "description": "Write a text file of the run's research folder (Research/...), kept for every later session of "
                       "the run: notes, candidate records (Research/candidates/<id>.json), the shortlist "
                       "(Research/shortlist.json), experiment code. Nothing in it is checked or counted.",
        "schema": {"type": "object", "properties": {"path": {"type": "string", "description": "Research/<folder>/.../<name>"},
                                                    "text": {"type": "string"}}, "required": ["path", "text"]}}
    t["research_list"] = {
        "description": "List the files of the run's research folder under a prefix (default Research/), with their sizes "
                       "and the round that last wrote each.",
        "schema": {"type": "object", "properties": {"prefix": {"type": "string"}}, "required": []}}
    return t


RESEARCH_TOOLS = _research_tools()


# The same tools in a run whose checker the service runs compiled (open_lane.instance compiled, the Lean service's
# scored.run): nothing is claimed and there is no instance theorem, so lean_check takes no claimed count and
# submit_candidate takes a checker with its soundness theorem, or a lemma.
LEAN_CHECK_COMPILED = (
    ("compile it against the protected modules of a network "
     "and a claimed count, which the service builds: the claim's (Protected.N_<network>_c<claimed>; "
     "with a certificate or a plan the name carries their hashes) and the network's "
     "(Protected.N_<network>, the same graph, weights and task). A module that imports the network's "
     "module alone is compiled once and stays compiled whatever the claimed count of later calls. "
     "The answer names the modules (`protected_modules`). ",
     "compile it against the protected module of a network, which the service builds "
     "(Protected.N_<network>: its graph, weights and task; the answer names it, `protected_module`). "),
    ("also returns a scoring preview: whether D uses only the counted language (the constants it is "
     "refused for, if not), its description size against the budget, with its largest "
     "definitions, and the last-bits test (what the compiled D certifies on the network, with its "
     "bill, and on copies whose weights differ in their last bits), measured as the score step "
     "measures them. ",
     "also returns what a submission of that checker would get, measured as the service measures it "
     "(`scoring_preview`): whether D uses only the counted language (the constants it is refused for, if not), its "
     "description size against the budget, with its largest definitions, the run (`run`: the count the compiled D "
     "certifies on the network with this call's `certificate` and `plan`, its bill, and the length they make) and "
     "the last-bits test (the count on copies whose weights differ in their last bits). "),
)
SUBMIT_COMPILED = (
    "Submit modules from your workspace to the acceptance service: your checker with its soundness proof (`scored`), "
    "or a lemma (kind auxiliary, with `theorem`). For a checker, the service has the kernel check the soundness "
    "theorem and then runs the compiled checker on the network itself, with the certificate and the plan you "
    "give: you claim no count and prove nothing about the run. Returns the receipt: status accepted or rejected "
    "with the reason, the axioms, the count the run certified (`certified_count`) and the scoring block (status "
    "scored or refused, the bill and the length). Each call counts against the submission budget.")


def _compiled_tools(table: dict) -> dict:
    import copy

    t = copy.deepcopy(table)
    lc = t["lean_check"]
    for old, new in LEAN_CHECK_COMPILED:
        if lc["description"].count(old) != 1:
            raise RuntimeError("lean_check's description changed: LEAN_CHECK_COMPILED no longer fits it")
        lc["description"] = lc["description"].replace(old, new)
    del lc["schema"]["properties"]["claimed_count"]
    lc["schema"]["required"] = ["path", "network"]
    lc["schema"]["properties"]["certificate"]["description"] = (
        "optional: the certificate the run is made with (numbers: integers, floats or [p, q]), as the scored block will give it")
    lc["schema"]["properties"]["plan"]["description"] = (
        "optional: the plan of a planned checker (natural numbers) the run is made with, as the scored block will give it")
    sc, base = t["submit_candidate"], Session.TOOLS["submit_candidate"]["description"]
    if not sc["description"].startswith(base):
        raise RuntimeError("submit_candidate's description changed: SUBMIT_COMPILED no longer replaces it")
    sc["description"] = SUBMIT_COMPILED + sc["description"][len(base):]
    props = sc["schema"]["properties"]
    del props["claimed_count"]
    props["theorem"] = {"type": "string", "description": "for a lemma (kind auxiliary): Candidate.<...>.<name>; left out otherwise"}
    props["scored"] = {"type": "object",
                       "description": "{checker, sound, certificate}: the names of your checker D and of its soundness "
                                      "theorem, and the certificate ([] when D reads none); and plan (natural numbers) "
                                      "for a planned checker D : List Nat → Checker"}
    props["kind"] = {"type": "string", "enum": ["performance", "auxiliary"],
                     "description": "performance (default): a checker with its soundness proof, named in scored; auxiliary: "
                                    "theorem is a lemma with any statement, accepted with no count and no score, listed to "
                                    "you in later rounds"}
    sc["schema"]["required"] = ["network", "modules"]
    return t


TOOLS_COMPILED = _compiled_tools(Session.TOOLS)
RESEARCH_TOOLS_COMPILED = _compiled_tools(RESEARCH_TOOLS)


def _free_tools() -> dict:
    """The tools of a free run's proof rounds (core/open_lane/workflow.py): the research inventory of a run whose
    checker the service runs compiled, with no phase in its wording (a free run has none), with run_python's
    `label_inputs` (labels as data) and with read_file's guide."""
    import copy

    t = copy.deepcopy(RESEARCH_TOOLS_COMPILED)
    for name in ("lean_check", "submit_candidate"):
        cut = t[name]["description"].find(" In the discovery phase")
        if cut < 0:
            raise RuntimeError(f"{name}'s description changed: the free inventory no longer fits it")
        t[name]["description"] = t[name]["description"][:cut]
        props = t[name]["schema"]["properties"]
        props["candidate_id"] = {"type": "string", "description": "optional: the research candidate this call is about "
                                                                 "(Research/candidates/<id>.json, given as <id>)"}
        props["question"] = {"type": "string", "description": "optional: what this call settles for that candidate"}
    t["submit_candidate"]["description"] += (" In this run the answer also has `arithmetic`: the fraction certified, the "
                                             "full length, the finishing cost and the score that follow from the receipt.")
    t["lean_check"]["description"] += (" In this run a preview's `arithmetic` gives the same sums for the previewed run, "
                                       "marked provisional: only a receipt is a scored result.")
    t["run_python"]["description"] += (
        " `label_inputs` asks for labels as data: rows of inputs, one row per input and one number per position (a token, "
        "or a real number where the inputs are real), given in the call (up to 20,000 rows) or as the path of a "
        "py/<name>.npy your code saved (up to 1,000,000 rows). Your code then has `label_inputs` (the rows, a numpy "
        "array) and `labels` (the correct output index of each row) in scope. model.py is in the folder: `from model "
        "import ...` gives the network's class, and torch is installed.")
    t["run_python"]["schema"]["properties"]["label_inputs"] = {
        "description": "optional: the inputs to label, a list of rows or the path py/<name>.npy"}
    t["read_file"]["description"] = t["read_file"]["description"].replace(
        "of a text file of the research folder (Research/...)",
        "of a text file of the research folder (Research/...), of the checker's rules (guide/checker.md)")
    if "guide/checker.md" not in t["read_file"]["description"]:
        raise RuntimeError("read_file's description changed: the free inventory no longer fits it")
    t["research_write"]["description"] = (
        "Write a text file of the run's research folder (Research/...), kept for every later round of the run: notes "
        "(Research/notes.md), candidate records (Research/candidates/<id>.json), experiment code and results. Nothing "
        "in it is checked or counted.")
    return t


FREE_TOOLS = _free_tools()


def tool_table(research: bool, compiled: bool, free: bool = False) -> dict:
    """A session's tools: the five, or the research inventory of a python_then_lean proof round; each as a run
    with an instance theorem words them, or one whose checker the service runs compiled. Or a free run's."""
    if free:
        return FREE_TOOLS
    if compiled:
        return RESEARCH_TOOLS_COMPILED if research else TOOLS_COMPILED
    return RESEARCH_TOOLS if research else Session.TOOLS


def start_drafts(cfg: dict) -> list[dict]:
    """The modules a fresh run's first session starts from (open_lane.start_drafts: path, with, note), as drafts:
    files the person running the run gives it, such as a checker of an earlier run adapted to today's library.
    They are placed like a session's unfinished modules, are never compiled before the agent begins and are
    not accepted: whatever the agent submits of them is checked as any other submission. `with` is a path in
    this repository or an absolute one."""
    out = []
    for r in (cfg.get("open_lane") or {}).get("start_drafts") or []:
        src = Path(r["with"]).expanduser()
        src = src if src.is_absolute() else REPO_ROOT / src
        if src.is_symlink() or not src.is_file():
            raise ToolError(f"open_lane.start_drafts: {r['with']} is not a file")
        data = src.read_bytes()
        text = data.decode("utf-8", "replace")
        if len(text) > MAX_SOURCE:
            raise ToolError(f"open_lane.start_drafts: {r['with']} is longer than a module may be ({MAX_SOURCE:,} characters)")
        out.append({"path": r["path"], "text": data, "set_apart": False, "lines": len(text.splitlines()), "sha256": _sha(data),
                    "saved_round": None, "compiled": None, "stopped": False, "given": True,
                    "note": (r.get("note") or "").strip() or None})
    return out


# Where a run_python call of a free round finds the inputs it asked labels for, and the labels
LABEL_FILES = ("labelled/inputs.npy", "labelled/labels.npy")

# The fixed rules lane's helpers.py names that lane's rules, which this lane's agent is not told
# (docs/decisions/agent-told-nothing.md), so the folder run_python's code runs in does not hold it.
RUN_PYTHON_HELPERS = False


def run_python_folder(model_source: str) -> dict[str, str]:
    """The text files in the folder run_python's code runs in, which it can read, by name: the wrapper around
    the agent's code (recipe.py), the model's code and the harness. (The rest is the weights and input.json.)
    The check before a run scans them as it scans the prompt."""
    from ..runner import sandbox_texts

    return {"recipe.py": WRAPPER, **sandbox_texts(model_source, helpers=RUN_PYTHON_HELPERS)}


WRAPPER = '''"""The open lane's run_python: the agent's code as a recipe, its output as the proof."""
import io, contextlib, os, sys, traceback
import numpy as np

CODE = @@CODE@@
OUTPUTS = @@OUTPUTS@@
INPUT_DIRS = @@INPUT_DIRS@@
LABELLED = @@LABELLED@@
HERE = os.path.dirname(os.path.abspath(__file__))


def make_proof(weights, info, knob):
    for d in ["py"] + INPUT_DIRS:
        kept = os.path.join(HERE, d)
        if os.path.isdir(kept) and kept not in sys.path:
            sys.path.append(kept)  # after the standard library and numpy: a file of yours never hides them
    for p in OUTPUTS:  # declared outputs are written at out/Research/...
        os.makedirs(os.path.dirname(os.path.join(HERE, "out", p)), exist_ok=True)
    # A file of py/ that the pipeline also runs by itself (covered.py, covered_wrong.py) is given weights, info
    # and np when it does. Imported here, it finds the same three names.
    import builtins
    builtins.weights, builtins.info, builtins.np = weights, info, np
    buf = io.StringIO()
    raised = None
    with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
        try:
            scope = {"weights": weights, "info": info, "np": np, "__name__": "__main__"}
            if LABELLED:  # the inputs the call asked labels for, and their labels, row for row
                scope["label_inputs"] = np.load(os.path.join(HERE, "labelled", "inputs.npy"))
                scope["labels"] = np.load(os.path.join(HERE, "labelled", "labels.npy"))
            exec(compile(CODE, "<run_python>", "exec"), scope)
        except BaseException as exc:
            buf.write(traceback.format_exc())
            if not (isinstance(exc, SystemExit) and exc.code in (0, None)):
                raised = (type(exc).__name__ + ": " + str(exc))[:500]
    text = buf.getvalue()
    for here in {HERE, os.path.realpath(HERE)}:  # paths as the code sees them: py/name.py, not the machine's folder
        text = text.replace(here + os.sep, "")
        raised = raised.replace(here + os.sep, "") if raised else raised
    return {"stdout": text[-20000:], "raised": raised}
'''
