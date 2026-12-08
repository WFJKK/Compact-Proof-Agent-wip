"""What a run config says for the two OpenAI backends (openai_backend.py, codex_backend.py), kept apart from them
so that core.run_config can check a config without loading a backend: where the API is, the prices a run's
budget is counted at, which variable may hold the key, and the environment a session's programs get when the
tools run in the process that holds the key.

Ported from the level-1 pipeline (level1/run_config.py) on 8 December 2026.
"""

from __future__ import annotations

import math
import os
from pathlib import Path

ANTHROPIC_KEY_VARIABLES = ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN")
OPENAI_KEY_VARIABLES = ("OPENAI_API_KEY", "CODEX_API_KEY")  # the Codex CLI's own; a run's key has a variable of its own
RESERVED = ANTHROPIC_KEY_VARIABLES + OPENAI_KEY_VARIABLES
HELD_FIELDS = ("model", "input", "tools", "stream", "store", "include")  # request fields the backend sets itself
PRICE_KEYS = ("input", "cached_input", "cache_write", "output", "long_context")
# What a program a session starts (the Lean service) may take from this process's environment when the tools run
# in the process that holds the key: what the Claude Code CLI hands its tools' server (claude_code.CLI_ENVIRONMENT
# without the CLI's own two), so that the service runs in the same environment under every backend.
PASSED_ON = frozenset({"PATH", "HOME", "USER", "LOGNAME", "SHELL", "LANG", "LANGUAGE", "TERM", "TMPDIR", "TMP", "TEMP", "TZ",
                       "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "ALL_PROXY", "http_proxy", "https_proxy", "no_proxy",
                       "all_proxy", "SSL_CERT_FILE", "SSL_CERT_DIR", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE"})
PASSED_ON_PREFIXES = ("LC_", "ACCEPT_")  # the locale's parts; the Lean service's test hooks, which its policy records


class ConfigError(ValueError):
    pass


NETWORK = frozenset({"HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "ALL_PROXY", "http_proxy", "https_proxy", "no_proxy", "all_proxy",
                     "SSL_CERT_FILE", "SSL_CERT_DIR", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE"})


def tool_environment(environ=None, network: bool = True, toolchain: bool = True) -> dict:
    """The environment of the programs a session starts, for a backend whose tools run in its own process (and of
    the Codex CLI and its tools' server): a short list, with no key in it whatever the variable is called.
    toolchain: the Lean toolchain on the search path. network=False leaves out the proxies and certificates too
    (what goes on a command line: a proxy's address can carry a login)."""
    environ = os.environ if environ is None else environ
    env = {k: v for k, v in environ.items() if (k in PASSED_ON or k.startswith(PASSED_ON_PREFIXES)) and (network or k not in NETWORK)}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    elan = Path("~/.elan/bin").expanduser()
    if toolchain and elan.is_dir() and str(elan) not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan}{os.pathsep}{env.get('PATH', '')}"
    return env


def prices_of(cfg: dict) -> dict:
    """The prices of the run's model, dollars per million tokens (config: openai.prices.<agent_model>)."""
    table = (cfg.get("openai") or {}).get("prices") or {}
    prices = table.get(cfg.get("agent_model")) if isinstance(table, dict) else None
    if not isinstance(prices, dict):
        raise ConfigError(f"openai.prices has no entry for the model {cfg.get('agent_model')!r}: without its prices "
                           "(dollars per million tokens: input, cached_input, output) the run's budget cannot be counted")
    return prices


def config_errors(cfg: dict) -> list[str]:
    """What is wrong with the openai block of a run billed through OpenAI's API: where the API is, and the prices
    its budget is counted at."""
    opts = cfg.get("openai")
    if not isinstance(opts, dict):
        return ["openai must be a mapping (base_url, request, idle_seconds, prices)"]
    errors = []
    unknown = sorted(set(opts) - {"base_url", "request", "idle_seconds", "prices"})
    if unknown:
        errors.append(f"openai has unknown keys {unknown}")
    if not isinstance(opts.get("base_url"), str) or not opts["base_url"].startswith(("https://", "http://127.0.0.1:", "http://localhost:")):
        errors.append("openai.base_url must be an https address (or a stand-in on this machine)")
    if not isinstance(opts.get("request"), dict):
        errors.append("openai.request must be a mapping of request fields (empty for none)")
    else:
        held = sorted(set(opts["request"]) & set(HELD_FIELDS))
        if held:
            errors.append(f"openai.request cannot set {held}: the backend sets them")
    idle = opts.get("idle_seconds")
    if isinstance(idle, bool) or not isinstance(idle, (int, float)) or not idle > 0:
        errors.append("openai.idle_seconds must be a positive number")

    def priced(block, where, need):
        for key in need:
            v = block.get(key)
            if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v) or v < 0 or (key in ("input", "output") and v == 0):
                errors.append(f"{where}.{key} must be a price in dollars per million tokens, not {v!r}")

    try:
        prices = prices_of(cfg)
    except ConfigError as exc:
        return errors + [str(exc)]
    where = f"openai.prices.{cfg['agent_model']}"
    extra = sorted(set(prices) - set(PRICE_KEYS))
    if extra:
        errors.append(f"{where} has unknown keys {extra}")
    priced(prices, where, ["input", "output"] + [k for k in ("cached_input", "cache_write") if k in prices])
    long = prices.get("long_context")
    if long is not None:
        if not isinstance(long, dict) or isinstance(long.get("above_input_tokens"), bool) or not isinstance(long.get("above_input_tokens"), int):
            errors.append(f"{where}.long_context must give above_input_tokens (a whole number) and its prices")
        else:
            priced(long, where + ".long_context", ["input", "output"] + [k for k in ("cached_input", "cache_write") if k in long])
    return errors


def key_variable_errors(name) -> list[str]:
    """Why a variable cannot hold an openai_api run's key: none when it can."""
    name = str(name or "")
    if not name.isidentifier() or name in RESERVED:
        return [f"api_key_env must name an environment variable other than {' and '.join(RESERVED)}, not {name!r}"]
    if "ANTHROPIC" in name.upper():
        return [f"api_key_env is {name}, which reads like an Anthropic key's variable: an openai_api run sends its key to "
                "OpenAI, so name the variable that holds the OpenAI key (CPL_OPENAI_KEY)"]
    return []
