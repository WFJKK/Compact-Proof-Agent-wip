# The agent is told nothing about what works on a network (10 November 2026)

## What happened

The open lane was set up in October on one condition: the agent starts from brute force and finds for
itself what makes a proof shorter (that the network can be contracted, that it is symmetric, where bounds
over groups of inputs hold). The prompt followed it: it says what a proof is and what it costs, and no rule.

The tools did not. Since 20 October `read_file` and `search_library` reached the whole Lean project: its
docs, its README and every source file. That project was written around the fixed rules lane, so what the
agent could read was

- descriptions of the rules that work on these networks, and their Lean sources and soundness proofs;
- the history of the earlier pilots: which proofs they found, by name, and how short they were;
- the README, which names the paper this work follows, a name the model folders forbid in any prompt.

The prompt itself pointed to one of these docs, pasted the interface with the rules for groups of inputs
in it, and the model folder's notes said that a checker "many times shorter than brute force" exists.

In the test run of 10 November (`pilot-linear-max2-test`, stopped in round 1) the agent read two docs and
the sources of the contraction, symmetry and interval rules, and computed the singular values of the
product of the weight matrices within ten minutes.

So no open-lane run since 20 October shows unaided discovery. The counts and lengths of those runs stand:
the service checked them. What they say about what an agent finds by itself does not.

## The decision

The agent is told the specification, what a proof is and what it costs. It is told nothing about what
works on a network: no rule, no earlier proof or its length, no doc. Four things keep that.

1. A surface (`core/open_lane/surface.py`, `core/open_lane/surface/<condition>/SURFACE.yaml`). What a run
   shows of the Lean project is a named list per knowledge condition. In the minimal condition: the
   specification, the network's semantics, the counted language with the single-input rule and its price,
   the allowlist, and the run's worked examples. No docs, no README, none of the fixed rules' sources. Where
   a file holds both (the interface, the task, the soundness file), the run shows an excerpt, kept in this
   repository: every line of an excerpt is a line of the Lean project's file, in order, except its own
   marked notes. `read_file` and `search_library` reach the surface and nothing else, and the prompt pastes
   what they serve. A run records a digest of what it shows and keeps it: a resume on a surface that
   changed is refused.
2. The prompt. It lists the files the run offers and points to no doc. The trap of a split instance, which
   it used to send the agent to a doc for, is stated in it. The model folder's notes say how the tools behave
   at a size, never how short a proof has been.
3. The check before a run starts (`core.loop.check_surface`), and again on a resume. The excerpts are parts
   of the files. Nothing the run sends, and no file its tools reach, matches an expression the surface
   forbids: the names and vocabulary of the fixed rules, of earlier runs and of the paper, with the model
   folder's own terms and its held-out networks. A run does not start otherwise, so a change in the Lean
   project or in a template that brings a hint back is found before an agent reads it.
4. The rule on proofs (`core/open_lane/offered.py`). The Lean library is compiled as one package, so the
   rules are in scope of every module the agent compiles, whether or not it can read them. A proof is
   therefore counted only if none of its own constants (a definition, a statement or a proof) mentions a
   constant of the library that the surface does not show. Lean is asked, as for the lock: its own record
   of where each constant is declared says whether the line is one the run shows, and the modules the
   service compiled say what a submission's constants mention. A constant Lean made itself (an equation of
   a definition, a matcher, a recursor) goes with the declaration its name extends, in whichever module
   Lean keeps it. Lean keeps such a constant with the first module that asks for it, which need not be the
   module of its declaration (on the whole library that holds for a fifth of the constants). Going by the
   keeping module had two faults: the equation of a rule that the soundness file keeps was taken for shown,
   and the rule with it; and a proof that unfolds a definition the run shows was taken for a use of what it
   does not show, where a module of the rules keeps that definition's equation. A constant with no
   declaration of the library behind it counts as shown if it is named outside the library's namespace (it
   belongs to Lean's own library or to Mathlib), and goes by the modules that keep it otherwise. What a
   shown definition unfolds to is not held against a proof. A structure with a field the run does not show
   may not be taken apart either (a pattern match, `cases`, its recursor or its constructor's injectivity
   lemmas bind every field, the hidden ones included): in the minimal condition, Interp and Task. The agent
   is told to use their projections. The agent is told at the compile and again with the receipt: which of
   its constants, and what they mention. A proof that is not clean stays accepted and is recorded without a
   length; the receipt is kept as the service wrote it. Before a run starts, Lean's reading is checked
   against constants the surface names as shown and as closed, on the library the project built. The base
   allowlist of the Lean service still admits the linear interval rule (`Interp.interval`), so without this
   rule a minimal-knowledge run would have scored a checker built on it.

The maximum-knowledge condition supplies the rules on purpose and keeps what it showed, without the README.

## What reaches the model besides the run's own text (11 November 2026)

The pilot's configuration (`config/pilot/linear-max2.yaml`, two rounds) was run through the real Claude Code
CLI (2.1.322) and the real Lean service, with the CLI's requests sent to a stand-in model server on the same
machine. The server recorded every request and answered with scripted tool calls; no model was called. Decoys
were put where Claude Code looks for instructions: the user's CLAUDE.md, rules, skills, sub-agents, hooks
and MCP servers; a CLAUDE.md, CLAUDE.local.md, AGENTS.md, rules and MCP servers in the folders above the
session's working folder, and a git history there; the auto-memory folder; an organisation's managed
configuration.

- The run's own text: the prompt, the five tools' descriptions, the tools' answers.
- What Claude Code adds: one line of system prompt ("You are a Claude agent, built on Anthropic's Claude
  Agent SDK."), a note on the environment (working folder, platform, model name, date, a token count), the
  token count after each tool call, two generic nudges (to keep the user informed; to ask for independent
  things together), and a placeholder tool it says never to call. None of it is about a network.
- With the backend's flags no decoy reached the model but two. The auto-memory folder's MEMORY.md is pasted
  as instructions; on a Mac it is empty, since the folder is keyed by the session's fresh working folder,
  and it is now switched off (`CLAUDE_CODE_DISABLE_AUTO_MEMORY`, with `CLAUDE_CODE_DISABLE_ORG_MEMORY`). An
  organisation's managed configuration (`/Library/Application Support/ClaudeCode` on a Mac) reaches the
  model whatever the flags say, its CLAUDE.md and what its hooks print: a machine that has one is refused.
  Without the flags every decoy reached the model.
- `run_python`'s folder held the fixed rules lane's `helpers.py`, whose proof function has the options
  symmetry, contract and approximate, next to split trees and "the contract rule". In the capture these
  were the only forbidden expressions that reached the model. The folder now holds the wrapper around the
  agent's code, `model.py`, the harness, the weights and input.json, and the check before a run scans its
  text files. Since 12 November it also holds `py/`, the files the agent's own code kept there.
- Lean names a file by its absolute path, which names the run and the machine's user. The agent is shown a
  module's path in Candidate/ instead (in Lean's messages and in receipts), and the mark for forbidden text in
  Lean's output is taken on that: in the first test run on the Mac, whose id begins with "pilot", every
  compile with a message had been marked.
- Every session keeps the CLI's init event (what it loaded). Anything beyond the five tools of the `cpl`
  server, connected, stops the run: another tool or MCP server, a skill, a slash command, a memory folder.
  Every run of the CLI in a session is checked, one that ran out of time on what the CLI printed until then,
  and the verdicts are kept next to the session's receipts (`context.jsonl`). If one run failed its check,
  printed nothing to check, or was answered by another model, the run stops and none of the session's proofs
  counts, after a resume too: they are recorded without a length. (The review of e6221f0 found that a session
  that ran out of time skipped the check, and a resumed one counted the proofs of the run that failed it.)
  Since 6477d65 the init event is checked as soon as the CLI prints it, and a session that fails is stopped
  there (in the cloud session's test, before any request to the model). In the cloud session the variables of the Claude Code session it ran
  in gave the CLI a browser's MCP server: the check found it, first after a whole session, then at once. A run
  started from a terminal inside a Claude Code session can meet the same, and is refused the same way.
- Not testable with a stand-in: what a claude.ai login adds. This version of the CLI has code for an
  account's and a team's memory, behind the login and switches Anthropic sets on its servers. Such a memory
  would show as a memory folder in the init event; anything that leaves no trace there would show only in
  what a real session receives. `python -m core.open_lane.context_check --config <run config>` runs one
  session as the backend does and asks the model to copy out everything it was given (one short session on
  the machine's login). It is a diagnostic, not a proof: the model's account can leave things out. A CLI
  that fails, reports nothing of what it loaded, or gets no answer is reported as inconclusive (exit 2).

The open lane has no API backend. One would send the run's own text and nothing else.

## What a cloud session hands the CLI (7 December 2026)

The level-1 pipeline found that a CLI started from inside a cloud Claude Code session takes that session's
environment, and with it would have given the model 20 browser tools and the session's claude.ai Project, whose
document names name the tasks. The init event shows tools (here they stop the session) but not what the CLI
adds to the request itself.

Measured here the same day, from a cloud session, with this pipeline's command line under an API key (`--bare`)
and Claude Code 2.1.337, against a stand-in for the Messages API:

- With the environment the CLI had (everything but the two key variables): the CLI appended a paragraph of
  instructions ("# Saving skills ...") to the run's system prompt, and sent the run's prompt in a second request
  that names a session for a list (entry point `remote_cowork`).
- With the environment it has now: the billing header, the CLI's line saying what it is, the run's system
  prompt, the prompt, and under `--effort` an empty system message; one request.

What changed:

- The CLI's environment is a short list (`claude_code.CLI_ENVIRONMENT`): the search path, home, user, shell,
  locale, terminal, temporary folders, time zone, proxies and certificates, `ANTHROPIC_BASE_URL`,
  `CLAUDE_CONFIG_DIR`, and under an API key the run's key variable. Before, it was everything but the two key
  variables. The Lean service's `ACCEPT_` hooks go to the tools' server in its own configuration.
- `--no-chrome` on every command line where the CLI has that switch (2.1.322, the Mac's on 3 December, and
  2.1.337 both have it).
- Before a run starts or resumes, and before a command that follows a run, its command line runs once against
  a stand-in for the Messages API (`core/agent/backends/isolation.py`, `standin.py`; 127.0.0.1 only; request
  bodies kept, headers never; under an API key a stand-in key, so the run's key never goes). Allowed: the run's
  tools and the CLI's placeholder for deferred tools; the billing header, the CLI's line, the run's system prompt
  and a note on the environment; the prompt, a context note with only the date and the account's e-mail, and
  empty further messages. Anything else stops the run before a model is asked, naming what it was. Each verdict
  goes to the run folder's `claude_code_checks.jsonl`. About one second.
- Checked with the real CLI: 2.1.337 and 2.1.322 pass with the new environment; 2.1.337 fails with the old one
  (the second request and the appended paragraph). `tests/test_claude_code_isolation.py`.

What it does not see: under a login, the environment note and the context note were not seen here (no login
in the cloud), so they are accepted in the form Claude Code writes them, and another form stops the run saying
what it was. What a claude.ai login adds beyond the request stays for `core.open_lane.context_check` (above).
Runs started from a terminal on the Mac had nothing of a Claude Code session in their environment; the check
now tests that instead of assuming it.

### What a login's command line sends (8 December 2026)

The first run under a login since the check exists (the Mac, `linear-max4-free-smoke-opus`) stopped at it, for
two forms the check had guessed wrong. No model was asked.

Measured the same day in a cloud session: a login's command line (no `--bare`) with a stand-in key through a
helper, against the stand-in, with Claude Code 2.1.332, 2.1.337 and 2.1.339, alone and with a session's seven
tools. Besides the billing header, the CLI's line, the run's system prompt, the prompt and the run's tools, the
CLI sends one thing: its note on the environment, as a system message after the prompt. Under `--bare` that
message is empty. The note's lines:

- the heading and one opening line;
- the working folder (a temporary folder named `cpl-claude-code-...`), whether it is a git repository, the
  platform, the shell and the system's version;
- two fixed lines on handling files a session downloads (this session has none);
- the model's name and ID with its knowledge cutoff, and the date.

The check now takes that message when every line has its form (`ENV_MESSAGE_LINE`, `ENV_MESSAGE_FIXED` in
`isolation.py`), and names in full a line that has none.

The context note of a login cannot be made in the cloud (no login there). Its e-mail part, as the Mac's next
try showed its beginning and as the program of all three versions holds it: "The user's email address is
...", then three fixed sentences on how the address may be used (only to identify the user; it is private;
never sent to an outside service without the user's approval). The check takes that form (`EMAIL_USE`), the
first sentence alone, or the address alone. Another form stops the run and is shown in full, without the
address. The note's last line has a new wording too ("Claude Code attached this context automatically; ..."
where an older CLI wrote "IMPORTANT: this context may or may not be relevant ..."): the Mac's third try
showed it whole, and the check takes exactly that line (`CONTEXT_TAIL_LINE`).

So a session under a login is told the model's name, the date and the account's e-mail address, and a session
under an API key is told none of them. Neither is told anything of the network.

## Neutral names (8 December 2026)

The repository names a network after what it was trained to do: `max4-v64-s0`, `rnn-2nd-argmax3-real-k1024-s0`.
Until this date the agent saw that name everywhere: in the prompt ("Network: max4-v64-s0"), in the Lean module it
imports (`Protected.N_max4_v64_s0`), in the tools' arguments and answers, and in the worked example
(`examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean`). A prompt that never says the task in words still
said it in every name. So did the model folder's name where a path carried it (`models/max4`).

The repository keeps its names. A run with `open_lane.neutral_names: true` (every free run must set it) gives the
agent other ones (`core/open_lane/neutral.py`):

| what | in the repository and the run's records | what the agent sees |
|---|---|---|
| the network | `max4-v64-s0` | `model` |
| its Lean modules | `Protected.N_max4_v64_s0`, `..._c<claimed>` | `Protected.N_model`, `Protected.N_model_c<claimed>` |
| the worked example | `examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean` | `examples/open_lane/example_run/Candidate/ExampleRun.lean` |
| the example's network | `Protected.N_max2_tiny_v8_s0` | `Protected.N_example` |
| the model folder in a path | `models/max4` | `models/model` |
| the run's folder in a path | `.../linear-max4-free-1/...` | `.../run/...` |

How it is done:

- **Lean.** The acceptance service names the protected modules for the alias (its policy v23: `--as model` on a
  compile, `"network_as": "model"` in a manifest). They hold the same graph, weights and task, checked against the
  same network file, so the agent's modules really do import `Protected.N_model`: nothing of the agent's is
  rewritten on the way to the service. The receipt keeps the network's own id (`network`) with the alias beside
  it (`network_as`), and the count, the bill and the length are the same.
- **The boundary.** A session keeps one table of names (`session.json`, `neutral`). Everything that goes to the
  agent is put in its names: the prompt, the rules file, the tools' descriptions, every tool answer and every
  refusal. What comes back is translated only where a name is an argument: a tool's `network`, and the worked
  example's path for `read_file`.
- **Modules from outside the run.** A start draft, a module carried from an earlier run with real names, and a
  replacement are put in the agent's names when they are placed in the workspace.
- **The check.** Before a run starts, everything it would show (the prompt's first part, the rules file, the
  tools' descriptions, the system prompts, the later sessions' texts, start drafts and their notes, the files in
  run_python's folder) is put in the agent's names and searched for any network's id and for the name of any
  model folder of the repository, alone or inside an identifier or a path. A run with one does not start
  (`core.loop.check_surface`).

A short hidden name is never replaced inside a longer word, and the run's id only where it is a folder of a path
(a run called `x` must not turn `text` into something else).

What no renaming removes: the theorem is about the Lean definition of a right answer. The agent reads
`Protected.N_model.task`, which is `maxTask 4 64` for the linear network, and `CompactCheck/Task.lean` says
`label x := x.foldl max 0`. That is the formal statement of which output counts as right, the same information
as the labels the agent is given as data, and a soundness proof cannot be written without it. It says what the
network is scored against, not how the network computes it, which is what the agent is to find.

## What this does not close

- Lean itself. The agent can ask Lean about any constant of the library (`#print`), a search tactic can
  offer it a lemma that is not shown, and unfolding the interpreter or a task prints the names of their
  hidden fields. The rule on proofs keeps a run from counting a proof built on what was found that way. It
  does not keep the agent from seeing it. The prompt asks it not to look, and a compile whose output matches
  a forbidden expression is marked in the session's log (`showed`) and named in the round's log, so that a
  reviewer reads what Lean printed before taking a round as unaided. Only the Lean project can close this:
  a base package that the rules are not part of, an interface and a task without the rules' fields
  (the ticket of 10 November).
- The machine. With Landlock (Linux) the agent's `run_python` code is confined to its folder: in the capture
  of 11 November its attempts to list the folders above were refused. With the sandbox in process mode (a
  Mac), the agent's `run_python` code can read files, and
  on a machine without Landlock the Lean service compiles the agent's modules unconfined, where Lean can
  read files too. A run that is to count as unaided needs a confined machine (docs/SERVER.md). A run on an
  unconfined machine says so when it starts.
- What the agent knows. The hygiene list keeps the paper's name out of what a run shows. It cannot remove
  what a model has read.
- The specification. The prompt states the task ("the correct output is the largest token"), and the
  networks' names contain the model's. That is what the theorem is about, not how the network computes it.
- Attention models, in part. The general single rule is on the surface (its price, its run, its
  correctness, as excerpts), so brute force on an attention network is within what a run offers. The bounds
  on `exp` and their soundness lemma (Exp.lean, ExpSound.lean) are not yet: a proof that uses the `exp`
  operation would rest on a lemma the run does not show. Before a pilot on an attention model, they get
  excerpts.
- The maximum-knowledge condition's docs tell of earlier runs. Not reviewed.

## What runs before this show

Open-lane runs from 20 October to 10 November: correct counts and lengths, no evidence about discovery.
The claim "the agent found this by itself" needs a run on this version, on a confined machine, with the
Lean project's base apart from its rules.
