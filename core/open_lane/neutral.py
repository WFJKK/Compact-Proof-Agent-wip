"""Neutral names (8 December 2026): what an agent is shown names its network `model`.

The repository names a network after what it was trained to do (the task, then the sizes and the seed), and so
did everything an agent saw: the prompt ("Network: <that id>"), the Lean module it imports (`Protected.N_<that
id>`), the tools' arguments and answers, and the worked example's path and names (a folder and a module named
after the example's own network). A name of that kind tells the agent the task, which a run must not
(docs/decisions/agent-told-nothing.md, "Neutral names", where the names are spelled out). The repository keeps
its names. A run with `open_lane.neutral_names` (every free run) gives the agent other ones:

- the run's network is `model` (a second one `model-2`, ...): in the prompt, in the tools, and in Lean, where the
  service names the protected modules for the alias (`Protected.N_model`; `--as`, `network_as`, its policy v23).
  The receipt keeps the network's own id beside the alias, so the run's records are of the real network;
- the worked example is `example_run/Candidate/ExampleRun.lean` on `Protected.N_example`;
- the run's id, where it is a folder of a path, reads `run`, and the model folder in a path `models/model`.

How: one table per session (table): the networks' neutral names, a list of (hidden, shown) pairs, longest
first, and the worked examples' paths. Everything that goes to the agent passes `shown`: the prompt, the
guide's files, the tools' descriptions and every tool answer or refusal, and the text of the modules a run is
given to start from. What comes back is translated only where a name is an argument: a tool's `network`
(hidden_network), and the path of the worked example for read_file (hidden_path). The agent's own files are
never rewritten: the names it is given are the names the service compiles against.

`leaks` is the check: the hidden names, and the names of the repository's model folders, that a text still holds.
The run's start refuses a prompt, a guide or a tool description with one (core.loop.check_surface).

What no renaming removes: the theorem is about the Lean definition of a right answer (`task`, which the agent
reads and must use to prove anything). That is the formal statement of "correct", not a description of how the
network computes it.
"""

from __future__ import annotations

import re
from pathlib import Path

ALIAS = "model"
RUN = "run"
EXAMPLE = "example"
# a hidden name this long is replaced wherever it stands; a shorter one only where it is not part of a longer word
PLAIN = 6
# a name the pipeline's own texts use as an illustration (core/open_lane/prompt.py: "for example Protected.N_..."),
# found there when a table is made, so that no network is named here
ILLUSTRATION = re.compile(r"for example Protected\.(N_[A-Za-z0-9]+_v\d+_s\d+)")
PROTECTED_NAME = re.compile(r"\bProtected\.(N_[A-Za-z0-9_]+?)(?:_c\d+|_h[0-9a-f]{16}|_p[0-9a-f]{16})?\b")


def under(name: str) -> str:
    """A name as Lean identifiers and module names spell it: every character that is no letter or digit is `_`."""
    return re.sub(r"[^A-Za-z0-9]", "_", name)


def aliases(network_ids: list[str]) -> dict[str, str]:
    """The run's networks under neutral names: the first is `model`, the others `model-2`, `model-3`, ..."""
    return {nid: (ALIAS if i == 0 else f"{ALIAS}-{i + 1}") for i, nid in enumerate(dict.fromkeys(network_ids))}


def enabled(cfg: dict) -> bool:
    return bool((cfg.get("open_lane") or {}).get("neutral_names"))


def _example_pairs(path: str | None, lean_project: Path | None, shown_as: str) -> list[tuple[str, str]]:
    """The names of one worked example (examples/open_lane/<base>_<kind>/Candidate/<Stem>.lean): its folder's
    base, its module, and the protected modules it imports."""
    if not path:
        return []
    parts = Path(path).parts
    out: list[tuple[str, str]] = []
    if len(parts) >= 2 and parts[-2] == "Candidate" and len(parts) >= 3:
        folder, stem = parts[-3], Path(parts[-1]).stem
        base = folder.rsplit("_", 1)[0] if "_" in folder else folder  # <network>_run and <network>_scored share <network>
        out.append((base, shown_as))
        out.append((stem, "".join(w.capitalize() for w in shown_as.split("_")) + "Run"))
    f = Path(lean_project) / path if lean_project else None
    if f is not None and f.is_file():
        for name in sorted(set(PROTECTED_NAME.findall(f.read_text(errors="replace"))), key=len, reverse=True):
            out.append((name, "N_" + shown_as))
    return out


def illustrations() -> list[str]:
    """The protected-module names the pipeline's own prompt texts give as examples."""
    text = (Path(__file__).parent / "prompt.py").read_text()
    return sorted(set(ILLUSTRATION.findall(text)))


def table(cfg: dict, network_ids: list[str], lean_project: Path | None = None) -> dict:
    """What a run with neutral names keeps for a session, {} for a run without: `aliases` (the networks' neutral
    names), `pairs` ((hidden, shown), longest hidden name first) and `paths` (the worked examples' paths as the
    agent names them, to the Lean project's own)."""
    if not enabled(cfg):
        return {}
    names: dict[str, str] = {}
    # the session's own networks first (`model`), then the run's others, which a text may still name (`model-2`)
    alias = aliases([*network_ids, *[n for n in (cfg.get("networks") or []) if isinstance(n, str)]])
    for real, shown_name in alias.items():
        names[real] = shown_name
        names[under(real)] = under(shown_name)
    ol = cfg.get("open_lane") or {}
    examples = [(ol.get(key), shown_as) for key, shown_as in (("example", EXAMPLE), ("second_example", EXAMPLE + "_2"))]
    of_examples: dict[str, str] = {}
    for path, shown_as in examples:
        for hidden, shown_name in _example_pairs(path, lean_project, shown_as):
            names.setdefault(hidden, shown_name)
            of_examples.setdefault(shown_name, hidden)
    for hidden in illustrations():
        names.setdefault(hidden, "N_" + ALIAS)
    model = str(cfg.get("model") or "")
    if "/" in model:  # the model folder in a path or a message; the folder's bare name is too short a word to replace
        names.setdefault(model, "models/" + ALIAS)
    out = {"aliases": alias,
           "pairs": [[h, s] for h, s in sorted(names.items(), key=lambda kv: (-len(kv[0]), kv[0])) if h and h != s],
           # the run's id, which is the person's to choose and often names the model: hidden where it is a folder of a path
           "folders": [[str(cfg["run_id"]), RUN]] if cfg.get("run_id") and str(cfg["run_id"]) != RUN else []}
    out["paths"] = {shown(path, out): path for path, _ in examples if path}
    # the examples' names as the agent has them, longest first, to their own: for a path beside the example's file
    out["examples"] = [[s, h] for s, h in sorted(of_examples.items(), key=lambda kv: (-len(kv[0]), kv[0]))]
    return out


def _pattern(hidden: str) -> re.Pattern | None:
    """How a hidden name is looked for: anywhere (None: a plain search) when it is long enough to be no word of
    its own, otherwise only where no letter or digit stands beside it."""
    return None if len(hidden) >= PLAIN else re.compile(rf"(?<![A-Za-z0-9]){re.escape(hidden)}(?![A-Za-z0-9])")


def _folder(hidden: str) -> re.Pattern:
    return re.compile(rf"(?<=/){re.escape(hidden)}(?=/|$|[\s\"',;:)\]])")


def shown(text, t: dict):
    """A text as the agent is shown it. Strings only; anything else is returned as it is."""
    if not t or not isinstance(text, str):
        return text
    for hidden, shown_name in t["pairs"]:
        if hidden in text:
            pattern = _pattern(hidden)
            text = text.replace(hidden, shown_name) if pattern is None else pattern.sub(shown_name, text)
    for hidden, shown_name in t.get("folders") or []:
        if hidden in text:
            text = _folder(hidden).sub(shown_name, text)
    return text


def shown_deep(value, t: dict):
    """A tool's answer as the agent is shown it: every string in it, keys included."""
    if not t:
        return value
    if isinstance(value, str):
        return shown(value, t)
    if isinstance(value, dict):
        return {shown(k, t): shown_deep(v, t) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return type(value)(shown_deep(v, t) for v in value)
    return value


def hidden_network(name, t: dict):
    """The run's network an agent names (`model`); the name as given when it is none of the aliases."""
    if not t or not isinstance(name, str):
        return name
    return {alias: real for real, alias in t["aliases"].items()}.get(name, name)


def alias_of(network, t: dict):
    """The neutral name of one of the run's networks, None in a run without neutral names."""
    return (t.get("aliases") or {}).get(network) if t else None


def hidden_path(path, t: dict):
    """The Lean project's path of a worked example the agent names by its neutral path, or of a file beside it
    in the example's folder; any other path as given (the agent's own files keep their names)."""
    if not t or not isinstance(path, str):
        return path
    if path in t["paths"]:
        return t["paths"][path]
    head = "examples/"
    if not path.startswith(head):
        return path
    rest = path[len(head):]  # the folder's own name holds the word the examples are renamed to
    for shown_name, hidden in t.get("examples") or []:
        rest = rest.replace(shown_name, hidden)
    return head + rest


def model_folder_names(repo: Path) -> list[str]:
    """The names of the repository's model folders: what a shown text must not hold (leaks)."""
    models = Path(repo) / "models"
    return sorted(p.name for p in models.iterdir() if p.is_dir() and (p / "model.py").is_file()) if models.is_dir() else []


def leaks(text: str, t: dict, repo: Path | None = None) -> list[str]:
    """The names a shown text still holds: a hidden name of the run, or a model folder's name where it stands
    alone or as a part of an identifier or a path (in a network's id, a module's name, a folder, a camel-case name)."""
    found = [hidden for hidden, _ in (t.get("pairs") or [])
             if hidden in text and (_pattern(hidden) is None or _pattern(hidden).search(text))]
    found += [hidden for hidden, _ in (t.get("folders") or []) if hidden in text and _folder(hidden).search(text)]
    if repo is not None:
        low = text.lower().replace("-", "_")
        for name in model_folder_names(repo):
            key = re.escape(name.lower().replace("-", "_"))
            camel = re.escape("".join(w.capitalize() for w in re.split(r"[-_]", name)))
            if re.search(rf"(?:^|[^a-z0-9]|_){key}(?:$|[^a-z0-9]|_)", low) or re.search(rf"(?<![A-Za-z0-9]){camel}(?![a-z0-9])", text):
                found.append(name)
    return sorted(set(found))


def shown_prompt(prompt, t: dict):
    """A prompt as the agent is sent it: both parts in its names."""
    if not t:
        return prompt
    return type(prompt)(shown(prompt.part1, t), shown(prompt.part2, t), prompt.stats)


def of_run(cfg: dict, network_ids: list[str]) -> dict:
    """The table of a run's session on these networks (table), with the run's own Lean project."""
    if not enabled(cfg):
        return {}
    project = (cfg.get("open_lane") or {}).get("lean_project")
    return table(cfg, network_ids, Path(project).expanduser().resolve() if project else None)
