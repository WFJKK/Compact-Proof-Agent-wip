"""The run's record as a later agent reads it: Run/ (8 December 2026).

The supervisor of a free run (core.open_lane.roles) reads everything the run produced and nothing from outside
it. What it reads is the run's own folder, through read_file and under one name, `Run/`, with shorter paths:

    Run/round_003/prompt.md                      the message round 3 was sent
    Run/round_003/transcript.md                  that session in order: reasoning, text, every tool call
    Run/round_003/answer.md                      its final answer
    Run/round_003/submissions/001/manifest.json  a submission: what was submitted,
    Run/round_003/submissions/001/receipt.json     what the service answered,
    Run/round_003/submissions/001/covered.py       the function that marks what the proof certifies, where one was saved
                                                   (covered_wrong.py with a proof of wrong inputs),
    Run/round_003/submissions/001/Candidate/X.lean and its modules
    Run/round_003/workspace/Candidate/X.lean     the Lean modules that session left, submitted or not

Nothing is copied and nothing can be written: a path is looked up in the listing of the rounds before the
reader's own, and a file that is not in the listing is not served. Research/, py/ and the accepted modules are
not here: the reader's own workspace starts with them, as every round's does. A run with neutral names serves
these files in the agent's names like everything else (core.open_lane.neutral): they were written in those names,
and the receipts' own network id is put in them on the way out.
"""

from __future__ import annotations

import re
from pathlib import Path

PREFIX = "Run/"
MODULE = re.compile(r"^Candidate/[A-Za-z_][A-Za-z0-9_]*(?:/[A-Za-z_][A-Za-z0-9_]*)*\.lean$")
MAX_BYTES = 20_000_000  # a file larger than this is listed with its size and not served


def _plain(p: Path) -> bool:
    return p.is_file() and not p.is_symlink()


def files(run_path: Path, before: int) -> dict[str, Path]:
    """The record of rounds 1 to before - 1: the path a reader names (after `Run/`) to the run's own file."""
    run_path = Path(run_path)
    out: dict[str, Path] = {}
    for k in range(1, int(before)):
        rd = run_path / f"round_{k:03d}"
        if not rd.is_dir():
            continue
        name = rd.name
        attempts = sorted(p for p in rd.glob("attempt_*") if p.is_dir())
        if _plain(rd / "prompt.md"):
            out[f"{name}/prompt.md"] = rd / "prompt.md"
        for a in attempts:
            head = name if a.name == "attempt_0" else f"{name}/{a.name}"  # a round has one session unless it was repeated
            for shown, real in (("transcript.md", a / "transcript.md"), ("answer.md", a / "response.md")):
                if _plain(real):
                    out[f"{head}/{shown}"] = real
            subs = a / "open_lane" / "submissions"
            for sub in sorted(p for p in subs.iterdir() if p.is_dir()) if subs.is_dir() else []:
                for fixed in ("manifest.json", "receipt.json", "covered.py", "covered_wrong.py"):
                    if _plain(sub / fixed):
                        out[f"{head}/submissions/{sub.name}/{fixed}"] = sub / fixed
                for f in sorted(sub.rglob("*.lean")):
                    rel = f.relative_to(sub).as_posix()
                    if MODULE.match(rel) and _plain(f):
                        out[f"{head}/submissions/{sub.name}/{rel}"] = f
            ws = a / "open_lane" / "workspace"
            for f in sorted(ws.rglob("*.lean")) if ws.is_dir() else []:
                rel = f.relative_to(ws).as_posix()
                if MODULE.match(rel) and _plain(f):
                    out[f"{head}/workspace/{rel}"] = f
    return out


def served(run_path: Path, before: int, path: str) -> Path | None:
    """The file a `Run/...` path names, None when the record has none of that name (or it is too large)."""
    if not isinstance(path, str) or not path.startswith(PREFIX) or ".." in path:
        return None
    f = files(run_path, before).get(path[len(PREFIX):])
    return f if f is not None and f.stat().st_size <= MAX_BYTES else None


def _lines(p: Path) -> int:
    try:
        with open(p, "rb") as f:
            return sum(chunk.count(b"\n") for chunk in iter(lambda: f.read(1 << 20), b""))
    except OSError:
        return 0


def map_text(run_path: Path, before: int) -> str:
    """The record's files, round by round, as the supervisor's prompt lists them."""
    import json

    listing = files(run_path, before)
    if not listing:
        return "The run has no finished round."
    rounds: dict[str, list[str]] = {}
    for shown in listing:
        rounds.setdefault(shown.split("/", 1)[0], []).append(shown)
    out = []
    for name in sorted(rounds):
        mine = rounds[name]
        parts = []
        for fixed, words in (("prompt.md", "the message it was sent"), ("transcript.md", "the session in order (reasoning, text, tool calls)"),
                             ("answer.md", "its final answer")):
            for shown in [s for s in mine if s.endswith("/" + fixed)]:
                parts.append(f"  {PREFIX}{shown}: {words}, {_lines(listing[shown]):,} lines")
        subs = sorted({s.split("/submissions/", 1)[0] + "/submissions/" + s.split("/submissions/", 1)[1].split("/", 1)[0]
                       for s in mine if "/submissions/" in s})
        for sub in subs:
            inside = sorted(s[len(sub) + 1:] for s in mine if s.startswith(sub + "/"))
            said = ""
            try:
                receipt = json.loads(listing[f"{sub}/receipt.json"].read_text())
                scoring = receipt.get("scoring") if isinstance(receipt.get("scoring"), dict) else {}
                said = receipt.get("status") or ""
                if receipt.get("status") == "accepted" and receipt.get("claim_kind") == "auxiliary":
                    said = "a lemma, accepted"
                elif receipt.get("status") == "accepted":
                    what = "wrong" if receipt.get("claim") == "wrong" else "correct"
                    said = f"accepted, {receipt.get('certified_count')} {what}" + (
                        f", length {scoring.get('length')}" if scoring.get("status") == "scored" else ", not scored")
            except (KeyError, OSError, ValueError):
                pass
            parts.append(f"  {PREFIX}{sub}/ ({said}): " + ", ".join(inside))
        left = sorted(s for s in mine if "/workspace/" in s)
        if left:
            parts.append(f"  {PREFIX}{left[0].split('/workspace/', 1)[0]}/workspace/: the Lean modules the session left: "
                         + ", ".join(s.split("/workspace/", 1)[1] for s in left))
        out.append(f"round {int(name.split('_')[1])}:\n" + "\n".join(parts))
    out.append("Research/, py/ and the accepted Lean modules (Candidate/) are in your own workspace, as the run left them.")
    return "\n".join(out)
