# Libraries the agent can search and read: Mathlib (4 December 2026)

## What was decided

The agent gets a way to look into Mathlib. A run names the libraries of general mathematics it offers
(`open_lane.libraries: [mathlib]`), and the agent's two reading tools then reach them: `search_library` with
`library`, and `read_file` with the path a search shows. Theorems are not pasted into a prompt for this.

## Why

What the agent had of Mathlib before:

| | |
| --- | --- |
| Use it in a proof | yes: a module may import `Mathlib.<anything>` |
| Read its source | no |
| Search it | no |
| Ask Lean (`exact?`, `#check`) | yes, at a compile each (60 a proof round, 3 in discovery) |

What the runs did with that:

- Accepted proofs imported 11 Mathlib modules in attn-max4-ptl-1 (sums, order, `linarith`, `ring`,
  `positivity`), 1 in linear-max4-ptl-1, and none of their own in the two runs on the recurrent network.
- In rnn-2nd-argmax3-real-ptl-1, 28 of 57 compiles failed, and seven of the errors were names that do not exist:
  `le_or_lt` three times (this Mathlib has `le_or_gt`), `Array.size_toArray` three times, `Bool.and_eq_true.mp`
  once. It never used `exact?`, and `#check` once. Its ten searches were of the Lean project's files, the only
  ones a search reached.
- No run used a larger theorem of Mathlib.

So the agent used Mathlib as far as it remembered it, and its memory is of an older Mathlib than the one
installed (the one for Lean 4.35.0-rc4: 8,599 files, about 190,000 theorems and lemmas).

## How it is built

- A library is a description file, `core/open_lane/library/<name>/LIBRARY.yaml`, read by
  `core/open_lane/libraries.py`. The pipeline's code names no library (a test holds it to that), so another
  library, such as one of our own general theorems, is another folder with its file.
- The same two tools, with more reach: the tools' names and number are unchanged, so nothing changes for a run
  that offers no library, and every run made before is such a run.
- A search ranks: declarations first, each with its statement, then other lines. Without that, a search for a
  theorem's name returns the proofs that use it before the theorem.
- The surface is untouched. It decides, file by file, what the agent sees of the Lean project's own library,
  which also holds rules written for these networks. A library here is another package, shown whole, and no path
  through it reaches the Lean project's files.

## What it does not do

- It does not tell an agent anything about its network: Mathlib is the same for every run.
- It adds no theorem. ReLU, softmax, margins and ranges of a linear function over a box are not in Mathlib; a
  library of those would be written in Lean and offered the same way.
- It does not change the prompt's structure. One paragraph says what the tools reach; the Lean that prompts
  paste today is as it was.
- It does not check an import for the agent: a file found by a search is imported by its path with dots, and
  compiles where the Lean project has that module compiled. The dry start says how many are not.

## Where it is

- `core/open_lane/libraries.py`, `core/open_lane/library/mathlib/LIBRARY.yaml`.
- `core/open_lane/session.py` (`search_library`, `read_file`, `Session.tools`), `core/open_lane/prompt.py`
  (`tools_text`), `core/run_config.py` (`libraries_errors`), `core/loop.py` (`check_libraries`),
  `core/open_lane/dry_start.py`.
- `config/pilot/linear-max4-ptl-3.yaml`, `attn-max4-ptl-2.yaml`, `rnn-2nd-argmax3-real-ptl-2.yaml`,
  `rnn-2nd-argmax10-real-ptl-1.yaml` offer Mathlib.
- Tests: `tests/test_libraries.py`.
