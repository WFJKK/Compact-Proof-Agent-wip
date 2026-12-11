# The agents after the proof agent (8 December 2026)

## The decision

A free run is no longer one agent. After the proof agent's rounds come, in this order:

| Agent | Rounds | Setting | What it does | Scored |
|---|---|---|---|---|
| Wrongness agent | 2 | `open_lane.wrongness: 2` | proves inputs wrong, on what the best proof left open | by F_w, apart from the run's score |
| Supervisor | 2 | `open_lane.supervisor: 2` | reads the run's whole record, reviews it, works on what the run left open | like any proof, reported as its own |
| (the lock) | | | the best proof of correct inputs is locked, the supervisor's included | |
| Cost agent | 1 | `open_lane.cost: true` | counts in Python and proves in Lean how the locked checker's cost grows with the sizes | never |
| Code reviewer | 1 | `open_lane.code_review: true` | reads the locked checker for numbers of the network written into it | never |

The proof rounds are as they were (5 in the prepared runs). Code: `core/open_lane/roles.py` (the agents, their
prompts and scores), `core/open_lane/stages.py` (the order, the lock, the results, the report),
`core/open_lane/record.py` (the run's record as the supervisor reads it), `core/open_lane/covered.py` (which
inputs a proof certifies).

## One way of building a prompt

Every agent's session is a free session: the seven tools, the rules file, the run's libraries, neutral names.
Each has a system message of its own and a message built from a template with slots. The blocks that describe
the model and the tools are the proof agent's own, word for word, taken from its template when a prompt is built
(`roles.free_blocks`): a change to the proof agent's template changes every prompt.

The sessions after the proof rounds used to get the older general template (72,000 characters, the five tools)
and the older system message. In a free run they no longer do.

## Wrong inputs: the claim is about the network alone

The Lean service has a claim for wrong inputs (its policy v24, `CompactCheck/SpecWrong.lean`): an input is
answered wrongly when another logit equals or exceeds the label's, and a proof gives W with
`W ≤ numWrong graph w task`. No input is both right and wrong, so with a proof of correct inputs C,

    C / T ≤ accuracy ≤ 1 − W / T

The wrongness agent works on what the best proof of correct inputs left open, and that subspace is modular. An
input a sound proof certified is correct, so every wrong input lies in the rest: a proof of wrong inputs needs
no word about which inputs were covered, and stays valid when a better proof of correct inputs comes. The
subspace enters in two replaceable places only:

- the score, through R = T − C: `F_w = L_w + γ × c × max(0, R − W)`, `score = c × R / F_w`;
- one block of the prompt (REMAINING SPACE), which says C, T, R and how to reach the rest.

How the rest is reached: the proof agent keeps `py/covered.py` in line with its best scored proof
(`covered(inputs)` marks what the proof certifies), `submit_candidate` saves it with the proof, and the pipeline
checks it deterministically: as many inputs marked as the proof certifies, and every marked input one the
network answers correctly (every input up to 2^25, drawn ones beyond; on real inputs, points drawn inside each
marked cell). The verdict is recorded and shown to the next agents. It is never part of a score.

The function is Python, not Lean. Lean certifies how many inputs a proof covers and never sees the function, so
that it marks the same inputs as the proof is tested, not proved. The test cannot catch a function that marks
the right number of correct inputs but another set than the checker's. That is safe because no score and no
theorem uses it: a wrong function only sends the next agent to look in the wrong place. The exact version would
be a Lean theorem per proof ("the count is the number of inputs the function marks"), which is more proof work
per submission and is not built.

The wrongness agent keeps the same kind of file for its own proof: `py/covered_wrong.py`, whose
`covered_wrong(inputs)` marks the inputs its proof proves wrong. It is saved with a scored proof of wrong inputs
and checked the same way: as many inputs marked as the proof certifies wrong, and every marked input one the
network answers wrongly.

## The supervisor and the lock

The supervisor is a fresh agent with the run's record under `Run/`, read-only: per round the message it was
sent, the session in order with the reasoning, the final answer, every submission with its receipt and modules,
and the Lean modules each session left. Its message has no score formula. It cannot be kept from seeing scores,
since the record is full of them, so its own receipts are the ordinary ones. Its proofs are recorded with
`stage: supervisor`: they are no part of the run's own frontier and are reported apart.

What it tries, in this order (the owner's, 8 December 2026): first a better compact proof of correct inputs.
With one, it goes on to prove more of the now smaller rest wrong; no proof of wrong inputs has to be redone,
since such a proof is about the network alone and stays valid under any coverage. Without one, it uses its idea
on the wrong inputs and improves the proof of wrong inputs.

Three parts, and the supervisor's two rounds (the owner's, 8 December 2026). After the wrongness rounds the T
inputs split into certified correct (C), proved wrong (W) and open (T − C − W). An open input is either correct
and not yet certified, or wrong and not yet proved wrong. On real inputs a cell can also be neither: it can hold
both right and wrong inputs, and then no count of cells settles it, on either side (the owner's, 11 December
2026; the prompt said otherwise until then, against `SpecWrongReal.lean`). There the prompt says so, and that a
proof that bounds the probability another way is not limited to whole cells. The agent that works on the open
part has to have read everything before it, and that is the supervisor, so it is no sixth agent: the supervisor
gets this brief and two rounds in place of one (`open_lane.supervisor: 2`; `true` is still one round).

- Its prompt gives the three parts with their counts and says how to reach the open one as code: `py/covered.py`
  and `py/covered_wrong.py` are in its workspace as the pipeline checked them, and an input is open where
  neither marks it. It is asked to settle as many open inputs as it can, from either side.
- A count adds only inside one proof. To certify more inputs it has to extend the best proof's checker so that
  one proof certifies them all; a second proof for the rest alone adds nothing. The same holds for wrong inputs.
  Its prompt says so.
- Its second round goes on from its first: the same workspace, its own answer in the prompt, and the record now
  with its first round in it.
- A file of `py/` that the agent imports in `run_python` finds `weights`, `info` and `np`, as it does when the
  pipeline runs it alone. Before this, importing `py/covered.py` there failed on those names.
- The other way round (9 December 2026): the pipeline's check runs the saved function as it ran in its session,
  as the file `py/covered.py` or `py/covered_wrong.py` among the session's `py/` files. Before this it ran a copy
  from another folder. In the first whole free run on a model (`linear-max4-free-smoke-opus-2`, round 2) the
  wrongness agent's function read a table it had saved beside it (`py/full_split.json`, found through
  `__file__`); the check did not find the table and called a function that was right unusable, so the supervisor
  got the counts without the function. With the fix the same function and table pass on every input: 33,329
  marked, 33,329 certified wrong, none answered correctly. The files it imports now have `weights`, `info` and
  `np` in the check too.

The lock is taken after the supervisor, so that a proof of its own can be the one locked. The cost agent and
the code reviewer then work on whichever proof of correct inputs finishes cheapest, and the report says whose
it is.

## The cost round

One session, one upper bound, for all sizes together, in the manner of Gross et al.'s count: the checker's steps
with the sizes as symbols, a cost beside each, added up. First in Python (`py/cost_formula.py`, whose
`cost(sizes, plan)` must return the locked proof's bill at this network's sizes; the pipeline runs it and
compares), then as one Lean theorem about the locked checker, submitted as a lemma (Lean is asked whether the
lemma's checker is the locked one, as for the older scaling question). Brute force's cost is stated by the
pipeline: T × p + E, with the forward pass's bill p measured on the shapes at this network's sizes and at each
size doubled. The rules file of the proof rounds now says: write no size of this network as a number in the
checker.

The older scaling question (`open_lane.scaling`, four theorems per size, a session per size) stays in the code
and is off in the prepared runs.

## What is not built

- A ready-made rule for a wrong input. The library gives the statement and two lemmas where such a proof ends
  (`wrong_of_output`, `wrong_of_singleOk_false`); what leads there is the proof's own work. Brute force on the
  rest is a price in the score, not a proof the agent is handed.
- The cost formula at a second size. The count is checked at this network's sizes only; running the locked
  checker on a network of another size needs a plan for that network.
- A transfer test of the locked checker on the model's other seeds without an agent (proposed, not decided).
- A Lean theorem that a covered function marks exactly the inputs its proof counts (above).

## Wrong cells on networks that read real numbers (10 December 2026)

The owner: "we definitely want wrongness rounds. of course for infinite input we can only claim that for the
space we are looking at". So on a network that reads real numbers the wrongness rounds count cells, as the proof
rounds do, and the claim is about the grid of cells:

- A cell is wrong when the network answers every real input in it wrongly. A proof with the count W claims
  `WrongCellsBound W`: the probability of a correct answer is at most 1 - W / T (the Lean service's policy v25,
  `CompactCheck/SpecWrongReal.lean`, with `wrongCellsBound_of_le` where a proof ends, as `cellsBound_of_le` on the
  other side). The statement is asked under the same table of cut-point bounds.
- A cell that the network's errors cut through is neither right nor wrong at every point: no proof counts it, so
  the two bounds leave a gap on any grid (on the 3-number network about 1.7% of the cells at 1,024 bins).
- The prompt, the tools and the run's log and report say cells there. K_w is shown as what it is there: an
  estimate (T times the sampled probability of a wrong answer), which no count of wrong cells reaches.
- covered_wrong.py marks cells; the pipeline tests a marked cell at points drawn inside it, and one point the
  network answers correctly settles that the cell is not wrong.
- Both prepared free runs on real inputs now have two wrongness rounds.

## A proof on real inputs that does not count cells (11 December 2026)

A claim on real inputs is a bound on a probability, and Lean accepts any proof of it. A proof may bound the
probability of a set of real inputs that is not made of whole cells (the Lean kit's `Kit/Real.lean` ends such a
proof). Such a proof cannot describe itself by cells, so the owner asked that it describe itself by points:

- covered.py may define `covered_points(x)` instead (covered_wrong.py: `covered_wrong_points(x)`): rows of real
  inputs in, one number per position, True where the proof covers the input.
- When the saved text defines it, the pipeline's check runs it in place of the function on cells, on 2^20 real
  inputs drawn from the standard normal distribution. The marked share must agree with the certified share C / T
  (W / T) within what drawing explains, and every marked input tested (a quarter of the drawn ones at most) must
  be one the network answers correctly (wrongly). The verdict records `on: points`.
- The agents after the proof are told which form they have, and that an input is open where neither function
  marks it. A function on cells applies to a real input through the cell the input lies in.
- Counting proofs keep the function on cells. Neither form is part of a score.

