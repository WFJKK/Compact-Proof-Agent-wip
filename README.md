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

$$R = \frac{B}{\mathrm{length} + c \cdot (\mathrm{right} - \mathrm{certified})}$$

- B: the cost of brute force, one exact forward pass on every input at the cost rule's prices, plus one per
  weight.
- length: the cost of checking the proof, the operations its checker does on the network's weights, plus one
  per weight and one per number in its certificate. The checker's code and its plan are not charged; their
  size is capped instead. The operations and their prices are the counted language of the Lean service
  (`Counted.lean`, `CountedOps.lean`).
- c: the cost of brute force on one input, one forward pass.
- right: the number of inputs the network answers correctly; certified: the number of them the proof
  certifies.

R is the value of the run's best proof and never below 1: brute force alone scores 1. A proof counts only if
the Lean service accepts it.

## Agentic setup / Auto-research

![The agentic flow of a run in the open lane](docs/figures/open-lane-flow.png)

## Implementation details

### What the agent is given

A proof has two parts, both written by the agent. The checker is a program that, run on the network's weights,
returns a number of inputs it certifies as answered correctly. The soundness proof shows that this number is
never more than the network gets right, whatever the weights. To write them the agent is given the following.

1. The network. Its PyTorch code, its weights in a Python sandbox, and the same network as a protected Lean
   module that the service generates.
2. Labels as data. Eight labelled inputs in the prompt, and the labels of any inputs it passes to `run_python`.
   It is never told in words what the network was trained to do.
3. The definitions, in Lean: what the network computes and what a right answer is. These are what the theorem
   is about. Of the project's own library, CompactCheck, a run on tokens is shown 20 files (9 whole, 11 as
   excerpts) and a run on real inputs 31 (19 whole, 12 as excerpts).
4. Counted arithmetic. A checker can touch a number of the network only through a small set of operations on
   exact rationals. It can read a weight, and it can add, subtract, multiply-and-add, take a minimum or a
   maximum and compare two numbers, at a price of 1 each.
5. Arithmetic on ranges, where a range is a lower and an upper bound of a number. It is built from the counted
   operations, and its rules come with their proofs. It is the same for any numbers and says nothing about the
   network.
6. On token networks, one ready-made rule, already proven. It runs the forward pass on one input in counted
   arithmetic and returns whether the answer is the right one, at the price of one forward pass. Calling it on
   every input is brute force. A run on real inputs has no such rule.
7. Two libraries of proven general mathematics, which it can search, read and import: Mathlib (about 190,000
   theorems) and MechLib, the project's own (167 definitions and theorems on weighted sums, softmax, ReLU,
   boxes, margins and sizes of matrix products, among them the general inequalities of Gross et al. 2024).
8. Seven tools, shown in the figure, a Python workspace and a research folder that are kept across rounds, and
   the checker's rules as a file it reads (`guide/checker.md`).

Everything else the agent builds itself. No rule it is given applies bounds to its network or settles a group
of inputs.

### The prompt

Every round is one fresh session, which gets a system message and one message. Python fills the slots of the
message's template, written `{...}`. Part 1 is the same in every round and part 2 is rebuilt from the run's
archive. The two PART lines are not sent. Below, lines longer than 110 characters are wrapped.

The system message:

```text
You are a mathematical mechanistic interpretability agent. You prove theorems about how neural networks
compute. In this run, use what you learn about the model’s internal computation to build a compact proof of a
lower bound on its accuracy. Use Python to develop and test hypotheses, and Lean to build checkers and prove
them sound. You are free to choose the order. Submit a working checker when you expect it to improve the
score. Only a scored receipt can establish a new best result.
```

The message:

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
F = L + c × max(0, K − C)
Score = B / best F, starting with brute force at F = B

T is the {UNIT} count, K the evaluator’s reference count of correct {UNITS}, E the weight count, B the
brute-force cost, and c the charge per remaining correct {UNIT}. Lean checks soundness and computes the count
and bill. Python reports the fraction, full length, finishing cost, and score. Use receipts for scored
results; label estimates and previews as provisional.
Evaluator values: T={T}, K={K} ({REFERENCE_KIND}), E={E}, B={B}, c={C_UNIT} ({C_SOURCE}).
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

Use Python or Lean in whatever order advances the proof. Save useful code and evidence as you go: each round
is a new session that remembers nothing of the one before, and what reaches it is your final answer,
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
