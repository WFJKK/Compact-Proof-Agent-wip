# Compact-Proof-Agent-wip

Building on the idea of compact proofs ([Gross et al. 2024](https://doi.org/10.48550/arXiv.2406.11779)),
explained below, we build an agentic pipeline in which an agent hill-climbs towards better compact proofs of
the accuracy of trained neural networks. The agent climbs on a single scalar reward, computed from the proof
alone, which we use as a measure of how well the network's mechanism has been understood. Every proof is
checked in Lean. This is work in progress; the design is in `docs/SPEC.md` and `docs/OPEN_LANE.md`.

## Big picture

What counts as a mechanistic explanation of a network is hard to grade. In this repo we take the most rigorous
approach, following [Gross et al. 2024](https://doi.org/10.48550/arXiv.2406.11779). An explanation is graded
by the mathematical proof about the model's performance that it supplies, which here is a lower bound on the
model's accuracy.

The simplest proof is brute force, for which we run every input through the network and compare the output
with the target answer. This gives the exact accuracy but no understanding. What we aim for instead is
compression.

Given some mechanistic understanding of the model, we expect to do better and to construct a proof that
settles whole groups of inputs at once, needs far fewer operations than a forward pass on every input, and is
in that sense more compact. An explanation can then be judged by two numbers. The first is how much it
shortens the proof, and the second is how tight the bound it proves is. Given such a metric for mechanistic
understanding, it is natural to try to automate the search for deeper explanations.

### The Pareto frontier

A proof therefore has two numbers:

- Accuracy lower bound: the share of all inputs it certifies as answered correctly.
- Length: the cost of checking it, in counted operations, shown as a percentage of brute force.

They work against each other. At the extremes, brute force certifies every input the network gets right at
100% of the length, and the empty proof costs almost nothing and certifies nothing. The proofs that no other
proof beats on both numbers form the Pareto frontier.

An agentic setup needs a single number that takes both axes into account. The most natural one is the area
under the frontier, Q below, where a(L) is the best accuracy certified by a proof of length at most L, E the
cost of reading the weights and B the cost of brute force.

$$Q = \frac{1}{\ln(B/E)} \int_E^B a(L) \frac{dL}{L}$$

This is the certified accuracy averaged over proof lengths on a log scale. In trial runs this reward could be
gamed by the agent, and quickly was. The area grows when partial proofs are handed in next to a full one. For
example, an argument that holds on 80% of the input space is also submitted cut down to the cheapest 40%, as a
second and shorter proof. This adds area but is no new discovery. In the next section we give a different
reward. It charges every input a proof leaves out at the brute-force price, so cutting a proof down no longer
pays. We have found it to work considerably better, and for the networks analysed below we saw essentially no
gaming.

## Reward function

The score of a run is

$$R = \frac{B}{\mathrm{length} + \gamma \cdot c \cdot (\mathrm{right} - \mathrm{certified})}$$

- B: the cost of brute force, one exact forward pass on every input at the cost rule's prices, plus one per
  weight.
- length: the cost of checking the proof, the operations its checker does on the network's weights, plus one
  per weight and one per number in its certificate. The checker's code and its plan are not charged; their
  size is capped instead. The operations and their prices are the counted language of the Lean service
  (`Counted.lean`, `CountedOps.lean`).
- c: the cost of brute force on one input, one forward pass.
- γ: a setting of the run, 1 unless a run says otherwise: the weight of each right input the proof leaves
  uncertified. Below 1, a shorter proof that certifies less can beat a longer one that certifies more.
- right: the number of inputs the network answers correctly; certified: the number of them the proof
  certifies.

R is the value of the run's best proof and never below 1: brute force alone scores 1. A proof counts only if
the Lean service accepts it.

## Agentic setup / Auto-research

### The different agents

- **Proof agent**, 5 rounds: finds how the network computes and submits a checker with a Lean proof that the
  checker never counts more inputs than the network gets right, which bounds the accuracy from below.
- **Wrongness agent**, 2 rounds: proves inputs wrong in what the best proof left open, which bounds the
  accuracy from above (on real inputs: cells wrong at every point).
- **Supervisor**, 2 rounds: a fresh agent that reads the whole record of the run, reviews it as a senior
  researcher would and works on what the run left open: a better proof first, then the inputs that are neither
  certified correct nor proved wrong, from either side.
- **Cost agent**, 1 round: counts in Python and proves in Lean how the best checker's cost grows with the
  network's sizes, against brute force's.
- **Code reviewer**, 1 round: reads the best proof's code and says whether its count comes from computing on
  the weights or from numbers of this network written into the code.

After the supervisor the pipeline locks the best proof of correct inputs, the supervisor's included; the cost
agent and the code reviewer work on that proof. No agent is shown the repository's name for the network, which
says what it was trained to do: each sees it as `model`.

![The agents of a run, and the flow of one round](docs/figures/open-lane-flow.png)

## Implementation details

### What the agent is given

Besides what its prompt and the figure show, every agent can search, read and import two libraries of proven
general mathematics:

- **Mathlib**: about 190,000 theorems.
- **MechLib**, the project's own: 666 definitions and theorems on weighted sums, softmax, ReLU, LayerNorm and
  RMSNorm, rotary position embeddings, convolutions, boxes, dual certificates, margins, counting by symmetry, sizes
  of matrix products (also from `LDLᵀ` certificates), and probabilities under normal inputs (half-spaces, thin
  slabs, wedges, cones, caps, orthants, pairs of slabs, the top two, the size of a normal vector, moments through
  ReLU, rational brackets for `Φ` and arcsin, concentration and the Poincaré inequality for Lipschitz functions,
  random projections (Johnson–Lindenstrauss), Pinsker's inequality for finite distributions, Taylor brackets for
  sine and cosine with arcsine bounds on all of [-1, 1], cones of three dimensions from their rays, the arc-cosine
  kernel, cones as shares of the ball, certified rational bounds for three half-spaces, the kernel and the
  chance that a margin is positive, the top values and ranks of exchangeable numbers, the law of the maximum and
  integrals bracketed bin by bin, step-by-step bounds for inputs read one at a time), bounds on a cone from its
  rays through ReLU, sorted values, errors through a stack of layers (a model and its simplified stand-in), as
  one distance or coordinate by coordinate (recurrent networks included), and the cross-entropy loss bounded
  from the logits and, under normal inputs, from linear margins, for any model trained with cross-entropy,
  language models included, with its total and accuracy on a finite set of examples and the floor for
  predictors that see only a feature, the radius of a normal vector independent of every cone, the
  binomial law of counts, the law of sorted values, ranks and top values in bins bracketed by products, and
  boxes and zonotopes of states through the steps, second moments on sectors of the plane (the exact mean
  squared error of a piecewise linear map of two normal inputs), and for language models such as GPT-2 its GELU,
  floating-point rounding errors (of sums, dot products, exp, tanh, square roots, divisions, softmax and GELU),
  logits and attention scores bounded by the weights after a LayerNorm, and how far a LayerNorm moves when the
  variance has a floor.
  [The list of its theorems, in plain words](docs/MECHLIB_THEOREMS.md); their [Lean statements][mechlib-index].
  A run offers all of it, or all but sixteen files close to a problem: the three that carry the proof ideas of
  Gross et al. 2024, the eight about cones and the five about the top values, ranks and sorted values of
  exchangeable numbers.

A run can also offer the **checker kit** (`open_lane.kit: true`; off by default): `CompactCheck/Kit/` in the
Lean service, the tools every accepted proof built for itself before it could say anything about its network.
It holds what each counted operation returns and charges, rules for `do` blocks, `if` and `for` loops, the
step from a checker's count to a count of inputs, what each operation of a graph computes (tensors as functions
of their multi-indices) with right answers from the logits, and, on real inputs, the endings through the
probability of a set of inputs. Theorems only, and nothing about a network or groups of inputs ([why, and what
the agents rebuilt](docs/decisions/checker-kit.md)).

[mechlib-index]: https://github.com/WFJKK/Compact-Proof-Checker/blob/425fe362ad1fbb6f23dedefe5eaa1841625f50ec/MechLib/INDEX.md

### The prompts

Every round of every agent is one fresh session, which gets a system message and one message. Python fills the
slots of the message's template, written `{...}`. Below, lines longer than 110 characters are wrapped. The
supervisor's system message and the proof agent's whole prompt are the project owner's words; the system messages
of the other three agents follow the proof agent's and are open to change.

<details>
<summary><b>Proof agent</b></summary>

The system message:

```text
You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks
compute. In this run, use what you learn about the model’s internal computation to build a compact proof of a
lower bound on its accuracy. Use Python to develop and test hypotheses, and Lean to build checkers and prove
them sound. You are free to choose the order. Submit a working checker when you expect it to improve the
score. Only a scored receipt can establish a new best result.
```

The message. Part 1 is the same in every round and part 2 is rebuilt from the run's archive. The two PART
lines are not sent. `{LIBRARY_USE}` is, in a run that offers the two libraries: "The libraries hold general
mathematics, proved once. Use them freely for the steps of your argument. They know nothing about this network:
the ideas must come from its weights, and the libraries may prove them cheaply. Study how this network computes,
form ideas of your own from its weights, and use the libraries to prove them." (The third sentence since
11 December; before, "They know nothing about this network, so do not build your proof from them alone.")

```text
PART 1: SENT EVERY ROUND

GOAL
Find a mechanistic property of this network’s computation that lets you certify more correct {UNITS}, or
certify the same {UNITS} more cheaply. Submit a checker and a Lean proof of its soundness. Aim to beat the
best cost of finishing shown for this round.

MODEL AND LABELED INPUTS
Network: {NETWORK_ID}. Sizes: {SIZES}. Lean import: {PROTECTED_MODULE}.
Input space: {INPUT_SPACE}. Output indices: {OUTPUT_SPACE}.
Examples (input, correct label): {LABELED_EXAMPLES}.
Python model in model.py:
{MODEL_SOURCE}
Example tool call that loads the weights, runs the model, and prints inputs, predictions, and ground-truth
labels:
{MODEL_QUICKSTART}

WHAT TO PROVE AND OPTIMIZE
{WHAT_TO_PROVE}

L = E + checker bill + number of certificate entries
F = L + γ × c × max(0, K − C)
Score = B / best F, starting with brute force at F = B

T is the {UNIT} count, K the evaluator’s reference count of correct {UNITS}, E the weight count, B the
brute-force cost, c the cost of brute force on one {UNIT}, and γ the weight of each correct {UNIT} left
uncertified. Lean checks soundness and computes the count and bill. Python reports the fraction, full length,
finishing cost, and score. Use receipts for scored results; label estimates and previews as provisional.
Evaluator values: T={T}, K={K} ({REFERENCE_KIND}), E={E}, B={B}, c={C_UNIT} ({C_SOURCE}), γ={GAMMA}.
Exact Lean definitions and Python arithmetic:
{METRIC_DEFINITIONS}

TOOLS AND WORKSPACE
run_python: inspect weights, run the model, and test hypotheses. `weights`, `info` and `np` are in scope, and
model.py is beside your code. Pass label_inputs (rows of inputs, or the path of a py/<name>.npy holding them)
to get aligned input–label pairs: `label_inputs` and `labels` are then in scope, row for row. Reuse Python
code in py/ (`save_as` keeps it, `import name` loads py/name.py).
lean_check: write and compile Candidate/ modules (the full `source`, or `edits` to the saved module). Preview
a checker’s count and bill with its certificate and optional plan: name it in `checker`.
submit_candidate: submit a checker and soundness proof for evaluation (`scored`), or submit an auxiliary lemma
(kind auxiliary, `theorem`). Its answer is the receipt.
read_file and search_library: read workspace files and locate definitions in the offered Lean
sources.{LIBRARY_TOOLS}
research_write and research_list: save and find work in Research/ across rounds.
Each tool’s own description gives its arguments. The tools answer one call at a time, and every answer says
what is left of this session’s budgets (`remaining`).
Workspace paths and access methods:
{WORKSPACE_MAP}
Checker rules, operation prices, submission format, and worked example:
{CHECKER_REFERENCES}

Use Python or Lean in whatever order advances the proof.{LIBRARY_USE} Save useful code and evidence as you go:
each round is a new session that remembers nothing of the one before, and what reaches it is your final answer,
Research/, py/ and your Lean modules. End your answer with these headings:
CLAIM: What you established and its status.
WHY IT HELPS: The mechanism and its effect on coverage and cost. Give C/T, L, and F for a scored proof.
NOTES: Useful files, failed approaches, and the next question worth testing.

PART 2: REBUILT EACH ROUND

ROUND {ROUND} OF {TOTAL_ROUNDS}. Scheduled rounds after this one: {ROUNDS_AFTER_THIS}.
Best scored proof or brute-force baseline: {INCUMBENT}
Recent submission outcomes, including reasons for refusals: {RECENT_RECEIPTS}
Previous notes, research files, and carried Lean modules: {HANDOFF}
Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
```

</details>

<details>
<summary><b>Wrongness agent</b></summary>

The system message:

```text
You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks
compute. In this run, use what you learn about the model’s internal computation to build a compact proof of an
upper bound on its accuracy: a proof of where its output is wrong. Use Python to develop and test hypotheses,
and Lean to build checkers and prove them sound. You are free to choose the order. Submit a working checker
when you expect it to improve the score. Only a scored receipt can establish a new best result.
```

The message. `{MODEL_BLOCK}`, `{TOOLS_BLOCK}` and `{CLOSING_BLOCK}` are the proof agent's own blocks (MODEL AND
LABELED INPUTS, TOOLS AND WORKSPACE, and the paragraph on how to answer), word for word and from the same file.
`{REST_ACCESS}` says how to reach what the best proof left: the function `py/covered.py` saved with that proof,
with the pipeline's check of it. That function is Python, written by the proof agent, not Lean: Lean certifies
how many inputs a proof covers, and the pipeline tests, without proving it, that the function marks that many
and only correct ones. The wrongness agent keeps the same kind of file for its own proof, `py/covered_wrong.py`.
On real inputs a proof that does not count whole cells defines `covered_points(x)` there instead (real inputs in),
checked the same way on real inputs drawn from the standard normal distribution.

```text
PART 1: SENT EVERY ROUND

REMAINING SPACE
The best proof of correct {UNITS} certifies C = {C} of T = {T}. This round works on the other R = {R}: prove
as many of them wrong as you can.
{REST_ACCESS}
Every wrong {UNIT} lies in this rest, because a certified {UNIT} is correct.

GOAL
Find a mechanistic property of this network’s computation that explains where its output is wrong. Submit a
checker that counts wrong {UNITS} and a Lean proof of its soundness. Aim to beat the best cost shown for this
round.

{MODEL_BLOCK}

WHAT TO PROVE AND OPTIMIZE
{WHAT_TO_PROVE_WRONG} With the run’s proof of correct {UNITS} (C = {C}), this certifies an accuracy between
C/T and 1 − W/T.

L_w = E + checker bill + number of certificate entries
F_w = L_w + γ × c × max(0, R − W)
Score = c × R / best F_w, starting with brute force on the rest at F_w = c × R

R = T − C is the number of {UNITS} the proof of correct {UNITS} left open, c the cost of brute force on one
{UNIT}, and γ the weight of each {UNIT} still open. Lean checks soundness and computes the count and bill. Use
receipts for scored results; label estimates and previews as provisional.
Evaluator values: T={T}, C={C}, R={R}, K_w={K_W} (reference count of wrong {UNITS}), E={E}, c={C_UNIT},
γ={GAMMA}.
Exact Lean definitions and Python arithmetic:
{WRONG_DEFINITIONS}

{TOOLS_BLOCK}
In this session every scored submission is a proof of wrong {UNITS}: the service is asked for the statement
above.

{CLOSING_BLOCK}

PART 2: REBUILT EACH ROUND

ROUND {ROUND} OF {TOTAL_ROUNDS} for wrong {UNITS}. Rounds of this kind after this one: {ROUNDS_AFTER_THIS}.
Best scored proof of wrong {UNITS}, or the baseline: {INCUMBENT}
Recent submission outcomes of these rounds, including reasons for refusals: {RECENT_RECEIPTS}
Previous notes, research files, and carried Lean modules: {HANDOFF}
Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
```

</details>

<details>
<summary><b>Supervisor</b></summary>

The system message:

```text
You are a senior mathematical mechanistic interpretability researcher. You supervise a research run in which
an agent proved theorems about how a neural network computes. Read the run’s record, judge what it established
and what it missed, and then try one better idea yourself. Use Python to test hypotheses, and Lean to build
checkers and prove them sound. Only a receipt can establish a result.
```

The message. `{MODEL_BLOCK}` and `{TOOLS_BLOCK}` are the proof agent's own blocks, word for word.
`{RECORD_MAP}` lists the files of the run's record: per round the message it was sent, the session in order
(reasoning, text, tool calls), its final answer, every submission with its receipt and its modules. A line of
part 2 can say that there is nothing: a run without wrongness rounds says so there.
`{TRY_ORDER}` is the order of what it tries: "Aim first at a better compact proof of correct inputs: one that
certifies more of them, or the same more cheaply. If you get one, the proof of wrong inputs still stands, since
a certified input cannot be wrong, and the rest left open is smaller: go on and prove more of that rest wrong.
If you get none, use your idea on the wrong inputs instead and improve the proof of wrong inputs. A count adds
only inside one proof: to certify more inputs, extend the best proof's checker so that one proof certifies them
all; a second proof for the rest alone adds nothing to it. The same holds for the wrong inputs." On a network
where no proof of wrong inputs is taken yet, only its first sentence and the one on counts.
`{LIBRARY_USE}` is the sentence on the libraries, as in the proof agent's message. `{LIBRARY_IDEAS}`, in a run
that offers MechLib (since 11 December): "Inspiration may also come from MechLib: MechLib/INDEX.md lists what
it proves."
`{OWN_ROUNDS}` says which of its two rounds this is, and in the second gives it its own answer and workspace of
the first. `{REMAINING_SPACE}` gives the three parts of the input space (certified correct, proved wrong, open)
and the two Python functions that mark the first two, and asks it to settle the open inputs from either side.

```text
PART 1: FIXED FOR THE SESSION

GOAL
You supervise a finished research run on this network. Read what it did, judge it as a senior researcher
would, then try one better idea yourself. The run’s agent worked for a score, which you will see in its
receipts and notes. You are not asked to raise it: judge the run by what it established about how the network
computes.

{MODEL_BLOCK}

WHAT A PROOF IS
{WHAT_TO_PROVE}
{WHAT_TO_PROVE_WRONG}
A receipt gives a proof’s count and its length: the weights it reads, the checker’s bill and the certificate’s
entries.

THE RUN’S RECORD
Run/ holds everything the run produced. It can be read and not changed.
{RECORD_MAP}

WHAT TO DO
1. Review. For each round: what was tried, what it showed about how the network computes, and why it stopped.
What did the agent believe and never test? What did it see and not follow up?
2. Choose. Name the one idea the record points to that would explain more of the network’s computation than
the run’s proofs do. Say what you expect to find and what would show you are wrong.{LIBRARY_IDEAS}
3. Try it. Test it in Python first. If it holds, turn it into a checker with a Lean proof and submit it.
{TRY_ORDER}{LIBRARY_USE}

read_file also reads Run/.
{TOOLS_BLOCK}

End your answer with these headings:
REVIEW: what the run did and where it went wrong or stopped short.
IDEA: the idea you chose and why.
RESULT: what you established and its status.
OPEN: what the next researcher should test.

PART 2: BUILT FROM THE RUN

{OWN_ROUNDS}Rounds of the run: {ROUND_SUMMARY}
Best proof of correct {UNITS}: {RIGHT_PROOF}
Best proof of wrong {UNITS}: {WRONG_PROOF}
Remaining space: {REMAINING_SPACE}
Accuracy certified: {ACCURACY_RANGE}
Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
```

</details>

<details>
<summary><b>Cost agent</b></summary>

The system message:

```text
You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks
compute. In this session, show how the cost of a finished proof’s checker grows with the sizes of the network:
count its operations in Python, then prove the count in Lean. Nothing in this session is scored. Only an
accepted lemma establishes the result.
```

The cost agent and the code reviewer work on the locked proof. In a free run both are sent the same first
part, in the proof agent's own words, and then their own text:

```text
PART 1: FIXED FOR THE SESSION

{MODEL_BLOCK}

WHAT A PROOF IS
{WHAT_TO_PROVE}
A receipt gives a proof’s count and its length: the weights it reads, the checker’s bill and the certificate’s
entries.

{TOOLS_BLOCK}

PART 2: THIS SESSION

{STAGE_TEXT}

Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
```

Its text (`{STAGE_TEXT}`). `{BRUTE_FORMULA}` is brute force's cost as the pipeline states it: T × p + E, with
the bill p of one forward pass measured at this network's sizes and at each size doubled.

```text
THIS SESSION: THE COST AT EVERY SIZE
The proof rounds are over. The best proof is {LOCKED} Nothing in this session is scored.

Show how the checker’s cost grows with the sizes of the network (on this network {SIZES}): first count in
Python, then prove the count in Lean.
1. Count. List the checker’s steps in order: each table it builds and each loop. For each step give how often
it runs and what one run costs, in the sizes. Where a count depends on the plan (how many pieces it makes),
name it as a parameter of its own. Save cost(sizes, plan) in {COST_FILE}: `sizes` is info["sizes"], `plan` the
plan the proof was accepted with (None without one). It must return this proof’s bill, {BILL}, at this
network’s sizes.
2. Prove. One theorem about the locked checker: for every size, all weights of those shapes, every certificate
and every plan, if its run succeeds then its bill is at most a constant times the leading term of your count.
Submit it as an auxiliary lemma.
3. Compare. Brute force costs {BRUTE_FORMULA}
Give the verdict: a smaller exponent, the same exponent with a smaller constant, or no gain.

LOCKED
{LOCKED_MODULES}
These modules are in your workspace: read them with read_file. They cannot be saved over. Your lemma goes in a
module of its own that imports them, and names {CHECKER}.
The certificate and the plan the proof was accepted with are in your Python workspace as py/locked_proof.json,
with the count and the bill of its receipt.

End with: STEPS (the table), THEOREM (its name and statement), VERDICT, ASSUMPTIONS.
```

</details>

<details>
<summary><b>Code reviewer</b></summary>

The system message:

```text
You are a careful reader of Lean code. You read the checker of a finished proof about a neural network and say
whether its count comes from what it computes on the network’s weights or from numbers of this network written
into its code. You prove nothing and submit nothing. Use Python and Lean only to inspect and to test what you
read.
```

Its first part is the cost agent's (above). Its text (`{STAGE_TEXT}`):

```text
THIS SESSION: READ THE CHECKER
The proof rounds of this run are over. The best of its scored proofs
that could be locked was of {FROM_NETWORK}: {FROM_RESULT}
{SEED_CHECK_RESULT}

This session proves nothing and scores nothing, and nothing in it can
undo what was accepted. Read that proof's checker as someone
who did not write it, and answer one question: does its count come from
what it computes on the network's weights, or from numbers of this
network that are written into its code?

Why it is asked. A checker pays for every operation on the weights it is
given. What its own code holds, and what that code computes on it, is
free. So a checker could hold this network's weights, or numbers worked
out from them, compare the real weights with them at a few operations
each, and do its real work for free on what it holds. Its length would
then say nothing about how the network computes. Two checks of the
service stand against that, and neither sees everything:
{GUARDS}
What they leave is yours to read.

WHAT TO LOOK FOR, in {CHECKER} and everything it uses
- Tables, long lists and long numerals. For each: what it is, how many
  numbers it has, and whether they are this network's weights or are
  computed from them. Compare them with the weights in run_python, also
  after rounding and scaling. Numbers about the task or the sizes are
  not the network's.
- Data that is not written as numbers but could hold them: long lists
  of true and false, long chains of constructors or of applications,
  many definitions that differ in little.
- Comparisons of a weight, or of something computed from a few weights,
  with a number from the code (`I.eq`, `I.lt`, `I.le` against `I.lit`
  of a stored number), and what happens to the count when one fails:
  does one input drop out, or does everything?
- Arithmetic the code does on its own numbers without the interpreter:
  plain `Nat`, `Int` or list arithmetic beyond indices, loop bounds and
  sizes. Does its result decide what is counted?
- Where numbers that do belong to this network enter. The certificate
  and the plan are the places for them: the certificate is charged, the
  plan is limited in bits, and neither is trusted. Look at the ones
  this proof was accepted with (below): what they hold, and whether the
  plan says more than where to look.
A number that the network's weights determine is not a fault by itself.
A threshold is one, and so is a place to look. The question is whether
work that should be charged is done on such numbers for free.

LOCKED
{LOCKED}
These modules are in your workspace: read them with read_file. They
cannot be saved over, and nothing can be submitted in this session.
lean_check and run_python work as before.{FREE}
The certificate and the plan that proof was accepted with are in your
Python workspace as py/locked_proof.json, with the count and the bill
of its receipt: read_file reads it, and run_python code opens it at
that path. lean_check takes them as `certificate` and `plan`, so that
its preview is the locked proof's own run.

HOW TO ANSWER
End with these sections in this order, each starting on its own line:

VERDICT: one word. clean (the count comes from what the checker computes
on the weights it is given), suspect (some of it rests on numbers of
this network in the code) or unclear.
FOUND: every table, numeral and comparison you looked at: its name, its
module and line, what it holds, and whether it is the network's. Say
what you compared with the weights and how.
NOTES: what you could not settle, and what a person should look at
first.
```

</details>
