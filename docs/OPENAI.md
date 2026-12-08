# OpenAI's models in the open lane

Two backends let an OpenAI model do the work of a run. Both were ported from the level-1 pipeline on 8 December 2026.
Every agent of a run (the proof agent, the wrongness agent, the supervisor, the cost agent, the code reviewer) runs
under the backend the run names. A session gets its system message, its prompt and its tools the same way under
each of them, so nothing else in a run changes.

| `backend` | Who answers | Who pays | Spending cap |
| --- | --- | --- | --- |
| `claude_code` | the Claude Code CLI | a Claude login, or an API key (`auth: api_key`) | `api_budget`, under a key |
| `openai_api` | OpenAI's Responses API | an API key (`auth: api_key`) | `api_budget`, counted by this pipeline |
| `codex` | OpenAI's Codex CLI | a ChatGPT login (`auth: login`) | none |

Neither was run against a real model in this pipeline while it was built. Both are tested against stand-ins: a
server on this machine in place of the API, and for Codex the CLI itself (version 0.172.0) talking to that server.

## What real runs have shown

The level-1 pipeline, which these backends come from, has run `openai_api` for real (its run folders, read on
8 December 2026): eight runs on 26 and 27 November, all with `gpt-6.2-astra`.

- Three full runs of five rounds at effort `max`: every round ended normally, at $5.76 to $8.41 and 34 to 57
  minutes a round, about $35 a run. One answer's stream was cut once and asked again by itself.
- Efforts `low` and `max` were taken. `ultra` was refused, with the API's own list of what it takes: none,
  minimal, low, medium, high, xhigh, max. So this pipeline's `effort: xhigh` needs no change.
- The key was in `CPL_OPENAI_KEY`, and the count used the `gpt-6.2-astra` prices that are in the config here.

The requests this pipeline sends are built by the same code. Two things are new here and so not yet shown:

- The tools. Level 1 had two, with descriptions of at most 914 characters. A free session here has seven, and
  two descriptions are longer than 1,024 characters (`lean_check` 1,454, `run_python` 1,482), the limit of
  OpenAI's older chat API. The Responses API's reference names no limit. If it refuses them, the first request
  stops the run with the API's reason, at no cost.
- Long sessions. A level-1 round had 45 turns; a session here may have 200 and a larger prompt. The whole
  conversation is sent with every turn, so a long session costs more per turn (a request over 272,000 input
  tokens is billed at the long-context prices) and ends at the model's context limit with what it submitted.

`codex` has not been run against a real model in either pipeline: none of the level-1 run folders is a Codex run.

## `backend: openai_api`

    export CPL_OPENAI_KEY=...          # your key; never OPENAI_API_KEY
    python3 -m core.loop run --config config/pilot/linear-max4-free-1.yaml \
        --set backend=openai_api --set auth=api_key --set api_key_env=CPL_OPENAI_KEY \
        --set agent_model=gpt-6.2-astra --budget-usd 60

- **The conversation.** This process talks to `POST <openai.base_url>/responses` itself; no CLI stands between.
  The session's system message goes as a developer message, the round's prompt as the user message, the session's
  tools as function tools. Nothing is stored at OpenAI (`store: false`); the model's reasoning comes back encrypted
  and is sent on with the next turn.
- **The tools** run in this process, through the same session as under Claude Code: the same budgets, clock,
  neutral names and lock. The model has no other tool, no file and no web.
- **The key** stays in the variable `api_key_env` names. Its value goes into the Authorization header only and is
  taken out of anything written. A variable named like an Anthropic key's is refused, so no run sends one
  company's key to the other. The Lean service is started with a short environment that holds no key; the agent's
  Python runs in the sandbox, whose environment is empty.
- **The budget** is `api_budget`, as under Claude Code, with one difference: no CLI counts the dollars, so this
  pipeline counts them from the tokens each answer reports, at `openai.prices.<agent_model>` in the config:

      cost = input × p_in + cached × p_cached + written × p_write + output × p_out

  The cap is checked after every answer. The prices were copied from the level-1 config (25 November 2026); the
  `gpt-6.2-astra` ones are those its real runs were counted at. The count is this pipeline's, not the invoice:
  after a first run compare `spend.jsonl` with OpenAI's usage page, and check another model's prices against the
  pricing page before using it. A model without an entry in `openai.prices` is refused.
- **What stops a run:** a refused key, an account that cannot pay, a model the key cannot use, or an answer from
  another model than the run's (then none of that session's proofs is counted). Rate limits and dropped
  connections are waited out and the same turn asked again. `python3 -m core.loop resume` goes on.
- **`effort`** is sent as `reasoning.effort`. The API takes none, minimal, low, medium, high, xhigh and max.
- **Left in the attempt's folder:** `openai_stream_NN.jsonl` (every request and answer as they came) and
  `transcript.md`. A block of reasoning shows as not given unless the API sent a summary of it.

## `backend: codex`

    codex login                         # once, with ChatGPT
    python3 -m core.loop run --config config/pilot/linear-max4-free-1.yaml \
        --set backend=codex --set agent_model=gpt-6.2-astra

- **A session** is one `codex exec --json --ephemeral ... -s read-only` with the prompt on stdin, an empty folder
  as the working directory, and the session's tools' server (the one Claude Code is given) attached.
- **Closed off.** Codex is a coding agent: left alone it gives the model a shell, file edits, the web and its own
  instructions. A run switches all of that off and replaces the instructions with the session's system message.
  This is checked twice. Before a session of a kind not yet checked, the CLI runs once against a stand-in for the
  API and what it would send a model is read: a tool or a text beyond the allowed ones stops the run before any
  model is asked (`codex_check.json`). After every session its events are read: a shell command, a file change, a
  web search, a sub-agent or a call to another tools' server stops the run, and that session's proofs are not
  counted.
- **Who pays:** the ChatGPT login only. The CLI has no spending cap, so `auth: api_key` is refused here; a key is
  billed through `openai_api`. The CLI's environment is a short list with no key in it.
- **The Codex home.** A home with an `AGENTS.md` is refused, because the CLI gives that file to every model it
  runs. Name another in `codex_home` and sign in there once: `CODEX_HOME=<that folder> codex login`.
- **One thing Codex cannot show:** its events name no model. That the run's model answered rests on the CLI's
  `-m` switch, where Claude Code and the OpenAI API are checked answer by answer.
- **Limits:** `open_lane.worker_seconds` is the session's wall clock and `open_lane.max_turns` bounds its tool
  calls. Usage limits are waited out; a login problem or a model the plan cannot use stops the run.
- **Left in the attempt's folder:** `codex_stream_NN.jsonl`, `codex_instructions.md`, `codex_check.json` and
  `transcript.md`.

## Where the code is

`core/open_lane/openai_backend.py`, `core/open_lane/codex_backend.py`, `core/open_lane/openai_config.py` (what a
config may say), `core/agent/backends/standin.py` (the stand-in for the API). Tests: `tests/test_openai_backend.py`,
`tests/test_codex_backend.py` (the tests with the real CLI run where `codex` is installed).
