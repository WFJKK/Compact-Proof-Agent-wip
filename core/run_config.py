"""Run configs: one YAML file per run, merged over config/defaults.yaml.

A run config must name `run_id` and `model` (the model folder) and may override
any default. Unknown keys are refused, so a typo never silently falls back to
a default. Relative paths are relative to the repository root.

A run may also set values when it starts (`python -m core.loop run ... --set
rounds_max=5`): they go on top of the run config before the merge, under the
same checks, and the run folder's config.yaml records the result.

A run config may build on another: `extends: <file>` (a path next to it) takes
that file's settings and puts its own on top, so what several runs share is
written once and a run on another model is a file of a few lines.

What an open-lane run takes from the Lean project for one architecture (the
worked example, further sources, notes for the agent) belongs to the model: a
model folder's config.yaml may carry them under `open_lane`, and they apply
unless the run config sets the same entry itself.
"""

from __future__ import annotations

import re
from pathlib import Path

import yaml

from .check.rules import generic_rules
from .util import REPO_ROOT, read_yaml

DEFAULTS_PATH = REPO_ROOT / "config" / "defaults.yaml"
REQUIRED = ("run_id", "model")
BACKENDS = ("fake", "manual", "api", "claude_code", "openai_api", "codex")
OPEN_LANE_BACKENDS = ("fake", "claude_code", "openai_api", "codex")  # the last two: the open lane only
METRICS = ("Q", "Q_grid", "Q_exact", "Q_above", "cost_of_finishing")
METRIC_KEYS = {"Q": "Q_median", "Q_grid": "Q_grid_median", "Q_exact": "Q_exact_mean", "Q_above": "Q_above_mean",
               "cost_of_finishing": "cost_of_finishing_geomean"}
SANDBOX_MODES = ("auto", "hardened", "container", "landlock", "seatbelt", "process")
THINKING_TYPES = ("adaptive", "enabled", "disabled")
EFFORTS = ("low", "medium", "high", "xhigh", "max")
FORBIDDEN_KEY_VARIABLES = ("ANTHROPIC_API_KEY",)
OPENAI_KEY_VARIABLES = ("OPENAI_API_KEY", "CODEX_API_KEY")  # the Codex CLI's own; never a run's


class RunConfigError(ValueError):
    pass


def resolve(path: str | Path) -> Path:
    """A path from a run config: absolute, home-relative, or relative to the repository."""
    p = Path(str(path)).expanduser()
    return p if p.is_absolute() else REPO_ROOT / p


def defaults() -> dict:
    return dict(read_yaml(DEFAULTS_PATH))


def read_run_config_file(path: str | Path, _seen: tuple = ()) -> dict:
    """A run config file as written, with the file it extends underneath (`extends: <file>`, a path relative
    to the file's own folder; a chain is followed). A setting that is a mapping in both (open_lane,
    api_retries) is merged entry by entry; anything else the extending file replaces."""
    path = Path(path)
    raw = read_yaml(path)
    if not isinstance(raw, dict):
        raise RunConfigError(f"{path}: a run config is a mapping")
    raw = dict(raw)
    parent = raw.pop("extends", None)
    if parent is None:
        return raw
    if not isinstance(parent, str) or not parent:
        raise RunConfigError(f"{path}: extends must be the path of another run config")
    parent_path = (path.parent / Path(parent).expanduser()).resolve()
    if parent_path in _seen or parent_path == path.resolve():
        raise RunConfigError(f"{path}: extends leads back to {parent_path.name}")
    if not parent_path.is_file():
        raise RunConfigError(f"{path}: extends {parent!r}, which is not a file")
    base = read_run_config_file(parent_path, (*_seen, path.resolve()))
    out = dict(base)
    for key, value in raw.items():
        out[key] = {**base[key], **value} if isinstance(value, dict) and isinstance(base.get(key), dict) else value
    return out


MODEL_OPEN_LANE_KEYS = ("example", "extra_sources", "notes", "task_text", "inputs")
INPUT_KINDS = ("tokens", "real")  # open_lane.inputs, the model folder's (core.model_folder: OPEN_LANE_FACTS)
INSTANCES = ("kernel", "compiled")  # open_lane.instance: who runs the checker on the network (the Lean service's scored.run)


def model_open_lane(model: object, instance: object = "kernel") -> dict:
    """The open-lane facts a model folder carries in its config.yaml (`open_lane`: the worked example and
    further sources in the Lean project, notes for the agent); empty without them. For a run whose instance
    the service runs compiled (open_lane.instance), the folder's `compiled` block replaces what it says for a
    kernel instance: another worked example (one with no instance theorem) and other notes (none, when the
    block gives none: the folder's notes are about getting an instance through the kernel). The folder's own
    loader checks their form (core.model_folder)."""
    block = None
    if isinstance(model, str):
        path = resolve(model) / "config.yaml"
        block = (read_yaml(path) or {}).get("open_lane") if path.is_file() else None
    block = block if isinstance(block, dict) else {}
    out = {k: v for k, v in block.items() if k in MODEL_OPEN_LANE_KEYS}
    if instance == "compiled":
        # no example unless the folder (or the run config, which comes after) names one for such a run: the
        # default example and a folder's own both carry an instance theorem, which such a run's prompt says a
        # proof does not have
        other = block.get("compiled") if isinstance(block.get("compiled"), dict) else {}
        out.update({"example": None, "notes": ""}, **{k: v for k, v in other.items() if k in ("example", "notes")})
    return out


def load_run_config(path: str | Path, run_id: str | None = None, overrides: dict | None = None) -> dict:
    raw = read_run_config_file(path)
    if run_id is not None:
        raw = {**raw, "run_id": run_id}
    if overrides:
        raw = apply_overrides(raw, overrides)
    return merge(raw, source=str(path))


def parse_overrides(items: list[str]) -> dict:
    """Command-line settings, KEY=VALUE each, as {KEY: value}. VALUE is read as YAML: 5, true, high, [single, skip]."""
    out = {}
    for item in items:
        key, sep, text = item.partition("=")
        key = key.strip()
        if not sep or not key:
            raise RunConfigError(f"--set {item!r}: write KEY=VALUE, for example rounds_max=5")
        try:
            out[key] = yaml.safe_load(text)
        except yaml.YAMLError as exc:
            raise RunConfigError(f"--set {item!r}: the value is not YAML ({exc})") from exc
    return out


def apply_overrides(raw: dict, overrides: dict) -> dict:
    """The run config with the command-line settings on top.

    A key names a setting (rounds_max) or one entry of a setting that is a mapping
    (open_lane.worker_seconds, api_retries.tries); the rest of that mapping stays
    as the run config or the defaults have it. The merge's checks then apply as to
    any run config: an unknown key or a wrong type is refused.
    """
    out = dict(raw)
    base = defaults()
    for key, value in overrides.items():
        head, _, entry = key.partition(".")
        if head == "run_id":
            raise RunConfigError("--set run_id: use --run-id")
        if not entry:
            out[head] = value
            continue
        current = out.get(head, base.get(head))
        if "." in entry or not isinstance(current, dict):
            raise RunConfigError(f"--set {key}: write a setting, or <setting>.<entry> for a setting that is a mapping")
        if head == "open_lane" and head not in out:
            current = {}  # the merge lays open_lane over the defaults and the model folder's entries itself
        out[head] = {**current, entry: value}
    return out


def merge(raw: dict, source: str = "run config") -> dict:
    base = defaults()
    unknown = sorted(set(raw) - set(base) - set(REQUIRED))
    if unknown:
        raise RunConfigError(f"{source}: unknown keys {unknown}")
    missing = [k for k in REQUIRED if k not in raw]
    if missing:
        raise RunConfigError(f"{source}: missing {missing}")
    cfg = {**base, **raw}
    if isinstance(raw.get("open_lane", {}), dict):
        # the defaults, then what the model folder says about itself, then the run config
        instance = raw.get("open_lane", {}).get("instance", base["open_lane"].get("instance", "kernel"))
        cfg["open_lane"] = {**base["open_lane"], **model_open_lane(raw.get("model"), instance), **raw.get("open_lane", {})}
        if instance == "compiled":  # the example of an instance put together from kernel facts has no place there
            cfg["open_lane"]["split_example"] = None
    validate(cfg, source)
    if cfg["open_lane"]["enabled"] and "rule_set" not in raw:
        raise RunConfigError(f"{source}: with the open lane on, rule_set must be written in the run config (no implicit default)")
    return cfg


def _number(cfg, key, errors, integer=False, minimum=None, positive=False):
    v = cfg.get(key)
    if isinstance(v, bool) or not isinstance(v, int if integer else (int, float)):
        errors.append(f"{key} must be {'an integer' if integer else 'a number'}")
    elif positive and v <= 0:
        errors.append(f"{key} must be positive")
    elif minimum is not None and v < minimum:
        errors.append(f"{key} must be at least {minimum}")


AUTH_MODES = ("login", "api_key")


def auth_errors(cfg: dict) -> list[str]:
    """Who pays a claude_code run (`auth`), and the dollars an API key may spend (`api_budget`)."""
    from .open_lane.api_budget import check

    auth = cfg.get("auth", "login")
    if auth not in AUTH_MODES:
        return [f"auth must be login or api_key, not {auth!r}"]
    backend = cfg.get("backend")
    if backend == "codex" and auth != "login":
        return ["the codex backend runs under a ChatGPT login only (auth: login); a key is billed through backend "
                "openai_api, which has a spending cap"]
    if backend == "openai_api" and auth != "api_key":
        return ["the openai_api backend bills an API key: set auth: api_key and api_key_env (CPL_OPENAI_KEY)"]
    if auth != "api_key":
        return []
    errors = []
    if backend not in ("claude_code", "openai_api") or not (cfg.get("open_lane") or {}).get("enabled"):
        errors.append("auth api_key is for the open lane's claude_code backend and its openai_api backend (the fixed "
                      "rules lane bills a key with backend api)")
    errors += check(cfg.get("api_budget"))
    if backend == "openai_api":  # the key's variable, where the API is, and the prices the budget is counted at
        from .open_lane.openai_config import config_errors, key_variable_errors

        errors += key_variable_errors(cfg.get("api_key_env")) + config_errors(cfg)
    return errors


def validate(cfg: dict, source: str = "run config") -> None:
    errors = []
    if not isinstance(cfg["run_id"], str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", cfg["run_id"]):
        errors.append("run_id must be letters, digits, '.', '_' or '-'")
    if not isinstance(cfg["model"], str) or not (resolve(cfg["model"]) / "model.py").is_file():
        errors.append(f"model {cfg['model']!r} is not a model folder")
    knobs = cfg["knob_values"]
    if (
        not isinstance(knobs, list)
        or not knobs
        or not all(isinstance(k, (int, float)) and not isinstance(k, bool) and 0 <= k <= 1 for k in knobs)
        or len(set(float(k) for k in knobs)) != len(knobs)
    ):
        errors.append("knob_values must be a non-empty list of distinct numbers in [0, 1]")
    for key in ("time_limit_s", "memory_limit_mb", "max_proof_mb", "check_timeout_s"):
        _number(cfg, key, errors, positive=True)
    for key in ("threads_per_recipe", "workers", "recipes_per_round", "rounds_max", "patience", "prompt_budget_tokens"):
        _number(cfg, key, errors, integer=True, minimum=1)
    for key in ("shown_top_recipes", "shown_last_attempts", "seed"):
        _number(cfg, key, errors, integer=True, minimum=0)
    for key in ("screen", "lean_spot_check"):
        if not isinstance(cfg[key], bool):
            errors.append(f"{key} must be true or false")
    b = cfg["baselines"]
    if not (isinstance(b, bool) or (isinstance(b, list) and b and all(isinstance(x, str) for x in b))):
        errors.append("baselines must be true (all), false (none) or a list of baseline names")
    if cfg["backend"] not in BACKENDS:
        errors.append(f"backend must be one of {BACKENDS}")
    if not isinstance(cfg["fake_responses"], list) or not all(isinstance(p, str) for p in cfg["fake_responses"]):
        errors.append("fake_responses must be a list of paths")
    if not isinstance(cfg["claude_code_command"], str) or not cfg["claude_code_command"]:
        errors.append("claude_code_command must name the Claude Code executable")
    if not isinstance(cfg.get("codex_command"), str) or not cfg["codex_command"]:
        errors.append("codex_command must name the Codex executable")
    if cfg.get("codex_home") is not None and (not isinstance(cfg["codex_home"], str) or not cfg["codex_home"]):
        errors.append("codex_home must be a folder (the Codex CLI's home, with its login) or null for the CLI's own")
    if cfg["backend"] in ("openai_api", "codex") and not (isinstance(cfg.get("open_lane"), dict) and cfg["open_lane"].get("enabled")):
        errors.append(f"backend {cfg['backend']} is for the open lane (open_lane.enabled)")
    if not isinstance(cfg["api_key_env"], str) or not cfg["api_key_env"]:
        errors.append("api_key_env must name an environment variable")
    elif cfg["api_key_env"] in FORBIDDEN_KEY_VARIABLES:
        errors.append(f"api_key_env must not be {cfg['api_key_env']}: Claude Code would bill its own work to that key")
    elif cfg["api_key_env"] in OPENAI_KEY_VARIABLES:
        errors.append(f"api_key_env must not be {cfg['api_key_env']}: the Codex CLI would bill its own work to that key; "
                      "a run's OpenAI key has a variable of its own (CPL_OPENAI_KEY)")
    errors += auth_errors(cfg)
    ws = cfg.get("api_workspace_env")
    if not isinstance(ws, str) or not ws or ws in FORBIDDEN_KEY_VARIABLES:
        errors.append("api_workspace_env must name an environment variable")
    rules = cfg["rule_set"]
    allowed = generic_rules()  # the generic rules and those adopted through the rule route (rules/)
    if not isinstance(rules, list) or not rules or not set(rules) <= set(allowed):
        errors.append(f"rule_set must be a non-empty list drawn from {list(allowed)}")
    if not isinstance(cfg["prompt_template"], str) or not (REPO_ROOT / "core" / "agent" / "prompts" / f"{cfg['prompt_template']}.md").is_file():
        errors.append(f"prompt_template {cfg['prompt_template']!r} is not in core/agent/prompts")
    thinking = cfg["thinking"]
    if thinking is not None and (not isinstance(thinking, dict) or thinking.get("type") not in THINKING_TYPES):
        errors.append(f"thinking must be null or a mapping whose type is one of {THINKING_TYPES}")
    if cfg["effort"] is not None and cfg["effort"] not in EFFORTS:
        errors.append(f"effort must be null or one of {EFFORTS}")
    if cfg["max_output_tokens"] is not None:
        _number(cfg, "max_output_tokens", errors, integer=True, minimum=1)
    retries = cfg["api_retries"]
    if not isinstance(retries, dict) or set(retries) != {"tries", "first_wait_s", "max_wait_s", "timeout_s"}:
        errors.append("api_retries must give tries, first_wait_s, max_wait_s and timeout_s")
    else:
        for key in retries:
            _number(retries, key, errors, positive=True)
    _number(cfg, "max_consecutive_refusals", errors, integer=True, minimum=1)
    if cfg["metric"] not in METRICS:
        errors.append(f"metric must be one of {METRICS}")
    gamma = cfg.get("finishing_gamma", 1.0)
    if isinstance(gamma, bool) or not isinstance(gamma, (int, float)) or not 0 < gamma < float("inf"):
        errors.append("finishing_gamma must be a number above 0 (1: an input a proof leaves out costs what brute force on it costs)")
    elif gamma != 1 and cfg["metric"] != "cost_of_finishing":
        errors.append("finishing_gamma other than 1 needs metric: cost_of_finishing, the one score with a term for what a proof "
                      "leaves uncertified (every prompt on it states the gamma the run is scored with)")
    ratio = cfg.get("budget_ratio")
    if isinstance(ratio, bool) or not isinstance(ratio, (int, float)) or ratio <= 1:
        errors.append("budget_ratio must be a number above 1 (each fixed budget is the previous one divided by it)")
    if cfg["metric"] == "Q_grid" and not (isinstance(cfg.get("open_lane"), dict) and cfg["open_lane"].get("enabled") is True):
        # the fixed rules lane's prompt tells the recipe its budget; an open-lane prompt states the grid itself
        tpl = REPO_ROOT / "core" / "agent" / "prompts" / f"{cfg['prompt_template']}.md"
        if tpl.is_file() and "{KNOB}" not in tpl.read_text():
            errors.append(f"metric Q_grid needs a prompt template with a {{KNOB}} placeholder (v2 or later), not {cfg['prompt_template']!r}")
    nets = cfg["networks"]
    if nets != "all" and (not isinstance(nets, list) or not nets or not all(isinstance(n, str) for n in nets)):
        errors.append('networks must be "all" or a list of network ids')
    if cfg["sandbox_dir"] is not None and not isinstance(cfg["sandbox_dir"], str):
        errors.append("sandbox_dir must be a path or null")
    if cfg["sandbox"] not in SANDBOX_MODES:
        errors.append(f"sandbox must be one of {SANDBOX_MODES}")
    if not isinstance(cfg["sandbox_image"], str) or not cfg["sandbox_image"]:
        errors.append("sandbox_image must name a container image")
    errors += open_lane_errors(cfg)
    if errors:
        raise RunConfigError(f"{source}: " + "; ".join(errors))


OPEN_LANE_KEYS = {"enabled", "lean_project", "work_dir", "python", "compile_calls", "compile_seconds", "python_calls", "submissions",
                  "max_turns", "worker_seconds", "notes_reserve_seconds", "python_workspace_mb", "python_workspace_files", "stall_rounds", "fake_scripts", "task_text", "example", "extra_sources", "knowledge", "second_example", "notes",
                  "seed_check", "scaling", "code_review", "split_example", "workflow_mode", "discovery_rounds", "libraries", "probe_compile_calls",
                  "probe_auxiliary_submissions", "probe_seconds", "research_workspace_mb", "research_workspace_files",
                  "continue_from", "continue_note", "carried_replace", "instance", "start_drafts", "scaling_steps", "scaling_names",
                  "inputs", "neutral_names", "wrongness", "supervisor", "cost"}
# The scaling proofs after a run (core/open_lane/scaling). A step is the session for the general checker, the
# sessions for every size of the network (one each), or the session for one size, named by its symbol.
SCALING_GENERAL = "general"
SCALING_SIZES = "sizes"
_SCALING_NAME = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")


def scaling_steps_errors(steps: object) -> list[str]:
    """What is wrong with open_lane.scaling_steps: a list of {parameter, minutes, usd}; a parameter is `general`,
    `sizes` (every size of the network that the list does not name) or the symbol of one size, each at most
    once; minutes and dollars positive. Whether a symbol is one of the network's sizes is known only with the
    network: the steps are checked against it when they are planned."""
    form = "open_lane.scaling_steps must be a list of {parameter, minutes, usd}"
    if not isinstance(steps, list) or not steps:
        return [form + ", at least one"]
    errors, seen = [], []
    for s in steps:
        if not isinstance(s, dict) or set(s) != {"parameter", "minutes", "usd"}:
            errors.append(form)
            continue
        if not isinstance(s["parameter"], str) or not _SCALING_NAME.match(s["parameter"]):
            errors.append(f"open_lane.scaling_steps: parameter must be `{SCALING_GENERAL}`, `{SCALING_SIZES}` or the symbol of a "
                          f"size, not {s['parameter']!r}")
            continue
        seen.append(s["parameter"])
        for key in ("minutes", "usd"):
            v = s[key]
            if isinstance(v, bool) or not isinstance(v, (int, float)) or v <= 0:
                errors.append(f"open_lane.scaling_steps: {s['parameter']}'s {key} must be a positive number")
    if len(set(seen)) != len(seen):
        errors.append("open_lane.scaling_steps: each parameter at most once")
    return errors


def scaling_names_errors(block: object) -> list[str]:
    """What is wrong with open_lane.scaling_names: {names: [{name, symbol, words}, ...], together: [[names], ...]}.
    A name is an entry of a size setting; names and symbols differ, a symbol is no step's name, and every name
    under `together` is listed. (A list, so that its order is kept when a run's config is written out.)"""
    form = "open_lane.scaling_names must be {names: [{name, symbol, words}, ...], together: [[<names>], ...]}"
    if not isinstance(block, dict) or set(block) - {"names", "together"} or not isinstance(block.get("names", []), list):
        return [form]
    entries, errors = block.get("names", []), []
    for entry in entries:
        if (not isinstance(entry, dict) or set(entry) != {"name", "symbol", "words"} or not all(isinstance(v, str) and v for v in entry.values())
                or not _SCALING_NAME.match(entry["symbol"])):
            errors.append(f"open_lane.scaling_names: {entry!r} must be a name with a symbol (letters, digits, _) and words")
    if errors:
        return errors
    names, symbols = [e["name"] for e in entries], [e["symbol"] for e in entries]
    if len(set(names)) != len(names) or len(set(symbols)) != len(symbols) or set(symbols) & {SCALING_GENERAL, SCALING_SIZES}:
        errors.append(f"open_lane.scaling_names: names and symbols must differ, and no symbol may be `{SCALING_GENERAL}` or `{SCALING_SIZES}`")
    groups = block.get("together", [])
    if not isinstance(groups, list) or not all(isinstance(g, list) and len(g) > 1 and all(isinstance(n, str) for n in g) for g in groups):
        errors.append(form)
    else:
        flat = [n for g in groups for n in g]
        if len(set(flat)) != len(flat) or any(n not in names for n in flat):
            errors.append("open_lane.scaling_names: a name under `together` is listed under `names`, and stands in one group")
    return errors


KNOWLEDGE_CONDITIONS = ("minimal", "maximum")
WORKFLOW_MODES = ("interleaved", "python_then_lean", "free")


def workflow_errors(cfg: dict, ol: dict) -> list[str]:
    """The workflow mode and its settings (core/open_lane/workflow.py). A config without them is interleaved."""
    errors = []
    mode = ol.get("workflow_mode", "interleaved")
    if mode not in WORKFLOW_MODES:
        return [f"open_lane.workflow_mode must be one of {', '.join(WORKFLOW_MODES)}"]
    for key in ("discovery_rounds", "probe_compile_calls", "probe_auxiliary_submissions"):
        if key in ol:
            _number(ol, key, errors, integer=True, minimum=0)
    if not isinstance(ol.get("neutral_names", False), bool):
        errors.append("open_lane.neutral_names must be true or false")
    # the sessions after the proof rounds that are built on the free prompt (core/open_lane/roles.py)
    wrongness = ol.get("wrongness", 0)
    if isinstance(wrongness, bool) or not isinstance(wrongness, int) or wrongness < 0:
        errors.append("open_lane.wrongness must be a whole number of rounds (0: none)")
        wrongness = 0
    if not isinstance(ol.get("cost", False), bool):
        errors.append("open_lane.cost must be true or false")
    supervisor = ol.get("supervisor", False)
    if not isinstance(supervisor, bool) and (not isinstance(supervisor, int) or supervisor < 0):
        errors.append("open_lane.supervisor must be true or false, or a whole number of rounds (true: one round)")
    asked = [key for key in ("wrongness", "supervisor", "cost") if ol.get(key)]
    if asked and mode != "free":
        errors.append(f"open_lane.{asked[0]} is for a free run (open_lane.workflow_mode free): its session is given the "
                      "free prompt's description of the model and the tools")
    if wrongness and ol.get("inputs") == "real":
        errors.append("open_lane.wrongness is for networks on tokens so far: the Lean service takes no proof of wrong inputs "
                      "on a network that reads real numbers")
    if "probe_seconds" in ol:
        _number(ol, "probe_seconds", errors, minimum=0)
    for key in ("research_workspace_mb", "research_workspace_files"):
        if key in ol:
            _number(ol, key, errors, positive=True, integer=key.endswith("files"))
    if mode == "free" and not errors:
        if ol.get("enabled") is not True:
            errors.append("open_lane.workflow_mode free needs open_lane.enabled: true")
        if ol.get("instance") != "compiled":
            errors.append("open_lane.workflow_mode free is for runs whose checker the service runs "
                          "(open_lane.instance: compiled)")
        if cfg.get("metric") != "cost_of_finishing":
            errors.append("open_lane.workflow_mode free is scored on the cost of finishing, which its prompt is written "
                          "for (metric: cost_of_finishing)")
        if ol.get("neutral_names") is not True:
            errors.append("open_lane.workflow_mode free needs open_lane.neutral_names: true: the agent is shown its "
                          "network as `model`, never by the repository's name for it, which says what it was trained to do "
                          "(docs/decisions/agent-told-nothing.md)")
    if mode == "python_then_lean" and not errors:
        if ol.get("enabled") is not True:
            errors.append("open_lane.workflow_mode python_then_lean needs open_lane.enabled: true")
        n, total = ol.get("discovery_rounds", 0), cfg.get("rounds_max")
        # a continuation, and a run given modules to start from, may go straight on with formalization
        least = 0 if ol.get("continue_from") or ol.get("start_drafts") else 1
        if isinstance(total, int) and not isinstance(total, bool) and not least <= n < total:
            errors.append(f"open_lane.discovery_rounds must be at least {least} and less than rounds_max ({total}) in "
                          "python_then_lean mode: the rounds after discovery are formalization's"
                          + ("" if least == 0 else " (0 only in a run that continues an earlier one, open_lane.continue_from, "
                                                   "or is given modules to start from, open_lane.start_drafts)"))
    return errors


def libraries_errors(ol: dict) -> list[str]:
    """open_lane.libraries: the libraries of general mathematics the agent may search and read, by name
    (core/open_lane/libraries.py; each has a description file there)."""
    from .open_lane import libraries

    names = ol.get("libraries")
    if names is None:
        return []
    if not isinstance(names, list) or any(not isinstance(n, str) for n in names) or len(set(names)) != len(names):
        return ["open_lane.libraries must be a list of library names, each once"]
    errors, defined = [], []
    for name in names:
        try:
            defined.append(libraries.definition(name))
        except libraries.LibraryError as exc:
            errors.append(f"open_lane.libraries: {exc}")
    for i, lib in enumerate(defined):  # mechlib and mechlib-plus are two views of the same files
        for other in defined[:i]:
            if libraries.same_files(lib, other):
                errors.append(f"open_lane.libraries names {other['name']} and {lib['name']}, two views of the same files: name one")
    return errors


def open_lane_errors(cfg: dict) -> list[str]:
    ol = cfg.get("open_lane")
    if not isinstance(ol, dict):
        return ["open_lane must be a mapping"]
    unknown = sorted(set(ol) - OPEN_LANE_KEYS)
    if unknown:
        return [f"open_lane: unknown keys {unknown}"]
    lib_errors = libraries_errors(ol)
    if lib_errors:
        return lib_errors
    errors = []
    if not isinstance(ol.get("enabled"), bool):
        errors.append("open_lane.enabled must be true or false")
    for key in ("compile_calls", "python_calls", "submissions", "max_turns", "stall_rounds"):
        _number(ol, key, errors, integer=True, minimum=1)
    _number(ol, "worker_seconds", errors, positive=True)
    if ol.get("compile_seconds") is not None:  # one lean_check's limit; a call may ask for up to 3,600 s
        _number(ol, "compile_seconds", errors, positive=True)
        cs = ol["compile_seconds"]
        if isinstance(cs, (int, float)) and not isinstance(cs, bool) and cs > 3600:
            errors.append("open_lane.compile_seconds must be at most 3600")
    _number(ol, "notes_reserve_seconds", errors, minimum=0)
    _number(ol, "python_workspace_mb", errors, positive=True)
    _number(ol, "python_workspace_files", errors, positive=True, integer=True)
    reserve, clock = ol.get("notes_reserve_seconds"), ol.get("worker_seconds")
    if all(isinstance(v, (int, float)) and not isinstance(v, bool) for v in (reserve, clock)) and reserve >= clock:
        errors.append("open_lane.notes_reserve_seconds must be less than open_lane.worker_seconds")
    if not isinstance(ol.get("fake_scripts"), list) or not all(isinstance(p, str) for p in ol["fake_scripts"]):
        errors.append("open_lane.fake_scripts must be a list of paths")
    for key in ("lean_project", "work_dir", "python"):
        if ol.get(key) is not None and not isinstance(ol[key], str):
            errors.append(f"open_lane.{key} must be a path or null")
    if ol.get("example") is None and ol.get("instance") == "compiled":
        errors.append("open_lane.example: a run with instance: compiled needs a worked example without an instance "
                      "theorem: open_lane.compiled.example in the model folder's config.yaml, or open_lane.example in "
                      "the run config")
    elif not isinstance(ol.get("example"), str) or not ol["example"]:
        errors.append("open_lane.example must be a path in the Lean project")
    if not isinstance(ol.get("extra_sources"), list) or not all(isinstance(p, str) for p in ol["extra_sources"]):
        errors.append("open_lane.extra_sources must be a list of paths in the Lean project")
    second = ol.get("second_example")
    if second is not None and (not isinstance(second, str) or not second.startswith("examples/") or ".." in second):
        errors.append("open_lane.second_example must be null or a path under examples/ in the Lean project")
    split = ol.get("split_example")
    if split is not None and (not isinstance(split, str) or not split.startswith("examples/") or ".." in split):
        errors.append("open_lane.split_example must be null or a path under examples/ in the Lean project")
    if not isinstance(ol.get("notes", ""), str):
        errors.append("open_lane.notes must be text")
    if ol.get("continue_from") is not None and (not isinstance(ol["continue_from"], str) or not ol["continue_from"].strip()):
        errors.append("open_lane.continue_from must be null, a run id under runs_dir or the path of a run's folder")
    if not isinstance(ol.get("continue_note") or "", str):
        errors.append("open_lane.continue_note must be text")
    elif ol.get("continue_note") and not ol.get("continue_from"):
        errors.append("open_lane.continue_note is shown with an earlier run's submissions: it needs open_lane.continue_from")
    swaps = ol.get("carried_replace") or []
    if not isinstance(swaps, list) or not all(
            isinstance(r, dict) and set(r) <= {"path", "with", "replaces_sha256", "note"}
            and isinstance(r.get("path"), str) and re.fullmatch(r"Candidate/([A-Za-z_][A-Za-z0-9_]*/)*[A-Za-z_][A-Za-z0-9_]*\.lean", r["path"])
            and isinstance(r.get("with"), str) and r["with"].strip()
            and isinstance(r.get("replaces_sha256"), str) and re.fullmatch(r"[0-9a-fA-F]{64}", r["replaces_sha256"])
            and isinstance(r.get("note") or "", str) for r in swaps):
        errors.append("open_lane.carried_replace must be a list of {path: Candidate/<Name>.lean, with: <file>, "
                      "replaces_sha256: <the sha256 of the carried version it replaces>, note: <text, optional>}")
    elif len({r["path"] for r in swaps}) != len(swaps):
        errors.append("open_lane.carried_replace names a module twice")
    check = ol.get("seed_check")
    if check is not None and not (isinstance(check, dict) and set(check) == {"network"} and isinstance(check["network"], str)):
        errors.append("open_lane.seed_check must be null or {network: <a development network of the model>}")
    if not isinstance(ol.get("scaling", False), bool):
        errors.append("open_lane.scaling must be true or false")
    if not isinstance(ol.get("code_review", False), bool):
        errors.append("open_lane.code_review must be true or false")
    if "scaling_steps" in ol:
        errors += scaling_steps_errors(ol["scaling_steps"])
    if "scaling_names" in ol:
        errors += scaling_names_errors(ol["scaling_names"])
    if ol.get("instance", "kernel") not in INSTANCES:
        errors.append(f"open_lane.instance must be one of {', '.join(INSTANCES)}")
    elif ol.get("instance") == "compiled" and ol.get("workflow_mode", "interleaved") not in ("python_then_lean", "free"):
        errors.append("open_lane.instance: compiled is for a python_then_lean run or a free run (open_lane.workflow_mode): "
                      "the prompts that tell the agent to leave the run to the service are those workflows'")
    starts = ol.get("start_drafts") or []
    name = r"Candidate(\.[A-Za-z_][A-Za-z0-9_]*)+"
    naturals = lambda v: isinstance(v, list) and all(isinstance(x, int) and not isinstance(x, bool) and x >= 0 for x in v)
    block_ok = lambda b: (isinstance(b, dict) and set(b) <= {"checker", "sound", "certificate", "plan"}
                          and all(isinstance(b.get(k), str) and re.fullmatch(name, b[k]) for k in ("checker", "sound"))
                          and isinstance(b.get("certificate", []), list) and ("plan" not in b or naturals(b["plan"])))
    if not (isinstance(starts, list) and all(
            isinstance(r, dict) and set(r) <= {"path", "with", "note", "scored"} and isinstance(r.get("path"), str)
            and re.match(r"^Candidate/([A-Za-z_][A-Za-z0-9_]*/)*[A-Za-z_][A-Za-z0-9_]*\.lean$", r["path"])
            and isinstance(r.get("with"), str) and r["with"].strip() and isinstance(r.get("note", ""), str)
            and ("scored" not in r or block_ok(r["scored"])) for r in starts)):
        errors.append("open_lane.start_drafts must be a list of {path: Candidate/<Name>.lean, with: <file>, note: <text>, "
                      "scored: {checker, sound, certificate, plan}} (scored is optional: the checker the module holds, for "
                      "the dry start to run and submit)")
    elif len({r["path"] for r in starts}) != len(starts):
        errors.append("open_lane.start_drafts names a module twice")
    elif any("scored" in r for r in starts) and ol.get("instance") != "compiled":
        errors.append("open_lane.start_drafts: `scored` names a checker for the service to run, which is for a run with "
                      "open_lane.instance: compiled")
    elif starts and ol.get("continue_from"):
        errors.append("open_lane.start_drafts is for a run that starts afresh: a run that continues another "
                      "(open_lane.continue_from) starts from that run's modules")
    if ol.get("knowledge") not in KNOWLEDGE_CONDITIONS:
        errors.append(f"open_lane.knowledge must be one of {', '.join(KNOWLEDGE_CONDITIONS)}")
    if ol.get("inputs", "tokens") not in INPUT_KINDS:
        errors.append(f"open_lane.inputs must be one of {', '.join(INPUT_KINDS)} (the model folder's config.yaml says which)")
    elif ol.get("inputs", "tokens") != model_open_lane(cfg.get("model")).get("inputs", "tokens"):
        errors.append("open_lane.inputs is the model folder's to say (its config.yaml), not a run's")
    elif ol.get("inputs") == "real" and ol.get("instance") != "compiled":
        errors.append("a network on real inputs is scored with its checker run by the Lean service: open_lane.instance compiled")
    errors += workflow_errors(cfg, ol)
    errors = [f"open_lane: {e}" if not e.startswith("open_lane") else e for e in errors]
    if ol.get("enabled") is True and not errors:
        project = ol.get("lean_project")
        if not project or not (Path(project).expanduser() / "scripts" / "accept.py").is_file():
            errors.append("open_lane.lean_project must be the Lean project (with scripts/accept.py)")
        else:
            for rel in [ol["example"], *ol["extra_sources"], *([second] if second else []), *([split] if split else [])]:
                if not (Path(project).expanduser() / rel).is_file():
                    errors.append(f"the Lean project has no {rel} (open_lane.example, open_lane.extra_sources, open_lane.second_example)")
        if cfg["backend"] not in OPEN_LANE_BACKENDS:
            errors.append("the open lane runs with backend fake, claude_code, openai_api or codex")
        tpl = REPO_ROOT / "core" / "agent" / "prompts" / f"{cfg['prompt_template']}.md"
        if tpl.is_file() and "{COUNTED}" not in tpl.read_text():
            errors.append(f"the open lane needs an open-lane prompt template (open_lane_v1), not {cfg['prompt_template']!r}")
    return errors
