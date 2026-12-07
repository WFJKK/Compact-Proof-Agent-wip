# The free workflow: one kind of round, the agent chooses the order (4 December 2026)

## What was decided

A third way to organise the proof rounds, `open_lane.workflow_mode: free`. Every round is the same kind of round:
the agent uses Python and Lean in the order it chooses, has the seven tools throughout, and may submit a scored
proof in any round. There is no discovery phase, no formalization phase, no shortlist and no Lean allowance. The
number of rounds is fixed (`rounds_max`) and patience ends none of them.

The run's owner wrote the system message and the prompt. The pipeline sends the system message word for word and
fills the prompt's slots from the run.

## What a free round is given

| | |
| --- | --- |
| System message | the owner's text (`FREE_SYSTEM_PROMPT`, core/open_lane/backends.py) |
| Prompt | core/agent/prompts/open_lane_free_v1.md, filled by core/open_lane/free_prompt.py |
| Tools | the seven: lean_check, run_python, search_library, read_file, submit_candidate, research_write, research_list |
| Labels | as data: eight labelled inputs in the prompt, and `label_inputs` in run_python |
| The checker's rules | a file the agent reads, `guide/checker.md` |
| Libraries | Mathlib and MechLib, searched and read, where the run offers them (`open_lane.libraries`) |

The prompt has the two parts every template has. Part 1 is the same every round: the network, labelled examples,
the model's code, a first tool call, what to prove, the evaluator's numbers, the exact definitions, the tools and
the workspace. Part 2 is rebuilt: the round, the best scored proof or brute force, the latest receipts, what the
earlier rounds left, and the session's budgets.

Part 1 is about 19,000 characters on the recurrent network on real inputs, where the formalization prompt of the
phased workflow is about 84,000. The difference is what is no longer pasted: the counting interpreter, its
interface, the arithmetic on ranges, the worked example and the rules a checker must keep. All of it is still
there to read, by path.

## Labels as data

The agent is not told in words what the network does (agent-told-nothing.md). That stays. What changes is that it
is given labels:

- The prompt shows eight inputs with their correct output index, drawn with the run's seed.
- `run_python` takes `label_inputs`: rows of inputs, one row per input and one number per position (a token, or
  a real number where the inputs are real). Given in the call (up to 20,000 rows) or as the path of a
  `py/<name>.npy` the agent's code saved (up to 1,000,000 rows). The code then has `label_inputs` and `labels`
  in scope, row for row.

The labels are computed by the model folder's `task.label`, in the pipeline's own process, outside the sandbox.
The sandbox folder holds the two arrays and never `task.py`. The check before a run refuses a prompt, a rules
file or a tool description that holds the folder's own name for its label (`GROUP_LABEL`) or its account of the
task (`DESCRIPTION`).

What this does and does not change: the label's definition was always in Lean, in the protected module's `task`,
which a soundness proof has to use. So the agent could always work out the task from Lean. Labels as data let it
test a hypothesis in Python without first translating that definition, and they make the model's accuracy on any
sample a one-line check.

## The checker's rules as a file

`guide/checker.md` is written into every session of a free run from
core/agent/prompts/open_lane_free_guide_v1.md. It holds what the phased prompts say in their sections on what a
proof is, the counted language, the limits, the run and the kernel: the exact statement, the plan, what a checker
may use, the description size, the last-bits test, compiled code, the preview, the submission format and the
run's own notes on its network. The Lean sources it names (CountedOps.lean, Counted.lean, the specification, the
worked example) are read with read_file.

The exact statement of the soundness theorem is also in the prompt, since a proof that does not match it is
refused.

The owner's prompt calls this "Checker contract". The pipeline's text says "Checker rules": the surfaces forbid
the word contract in anything a run shows the agent, because it is the name of a rule of the fixed rules lane.

## The sums

The prompt states the score as the owner wrote it:

    L = E + checker bill + number of certificate entries
    F = L + c × max(0, K − C)
    Score = B / best F

and gives T, K, E, B and c as the run's score uses them (core/scoring.py). c is B / T unless the run has a
brute-force baseline record, as before.

"Python reports the fraction, full length, finishing cost, and score" is made true at the moment of a receipt: in
a free round the answer of submit_candidate has `arithmetic` (fraction, length, finishing cost, score, and
whether it beats the best so far), and a lean_check preview has the same sums marked provisional. A proof that
certifies nothing never enters the score, as before, and its `arithmetic` says so.

## What is unchanged

- What counts: receipts. Nothing in Research/, in Python or in a preview enters a frontier or a score.
- The rounds: their number is `rounds_max`, a round is one fresh session, and what passes from one round to the
  next is the agent's answer, Research/, py/ and its Lean modules. The answer is carried from its CLAIM heading
  on.
- The sessions after the proof rounds (the code review, a seed check, the scaling question) and their texts.
- The interleaved and the python_then_lean workflows, their templates, tools and tests.
- The surfaces, and the check before a run: it now also scans the free prompt, the rules file and the tools' own
  descriptions, which a free run's prompt does not repeat.

## What a free run needs

`open_lane.instance: compiled` (the service runs the checker), `metric: cost_of_finishing` (the prompt is written
for it) and one network. The four prepared runs have a free version each, which differs from its base in the
mode alone:

| Run | Base |
| --- | --- |
| config/pilot/linear-max4-free-1.yaml | linear-max4-ptl-3 |
| config/pilot/attn-max4-free-1.yaml | attn-max4-ptl-2 |
| config/pilot/rnn-2nd-argmax3-real-free-1.yaml | rnn-2nd-argmax3-real-ptl-2 |
| config/pilot/rnn-2nd-argmax10-real-free-1.yaml | rnn-2nd-argmax10-real-ptl-1 |

## What to keep in mind when reading a result

- A free run and a phased run of the same network differ in more than the order of work: the free run has labels
  as data and a prompt a quarter as long. A difference between the two is not the effect of the order alone.
- With K below T, the first input a scored proof certifies moves the score from 1 to about T / K (1.016 on the
  recurrent network on three real numbers), because F then starts from c × K and brute force from B = c × T.
  This is the score as it was; the free prompt states it more plainly.
