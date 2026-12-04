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
  size is capped instead. The operations and their prices are under
  [The counted language](#the-counted-language).
- c: the cost of brute force on one input, one forward pass.
- right: the number of inputs the network answers correctly; certified: the number of them the proof
  certifies.

R is the value of the run's best proof and never below 1: brute force alone scores 1. A proof counts only if
the Lean service accepts it.

## Agentic setup / Auto-research

![The agentic flow of a run in the open lane](docs/figures/open-lane-flow.png)

The prompt of step 1 is under [The prompt](#the-prompt).

### What the agent is given

A proof has two parts, both written by the agent. The checker is a program that, run on the network's weights,
returns a number of inputs it certifies as answered correctly. The soundness proof shows that this number is
never more than the network gets right, whatever the weights.

To write them the agent has Lean 4 with all of Mathlib, and the network as a protected module that the service
generates. Of the project's own library, CompactCheck, a run shows 20 files, 9 whole and 11 as excerpts. They
give the agent four things.

1. The definitions. What the network computes, with its forward pass written out as a mathematical function of
   the weights and the input (`Network`, `Tensor`, `Eval`, `Semantics`, `SemanticsKernel` and the network's own
   `graph`), and what a right answer is (`Spec`, `Task`, `Walk`, `LinAlg`). These are what the theorem is
   about. Nothing runs them and they cost nothing.
2. Counted arithmetic. A checker can touch a number of the network only through a small set of operations on
   exact rationals. It can read a weight, and it can add, subtract, multiply-and-add, take a minimum or a
   maximum and compare two numbers, at a price of 1 each. The full list with prices is under
   [The counted language](#the-counted-language). A proof has to show that what a checker computes with these
   says something true about the network of point 1.
3. One ready-made rule, already proven. It is a function a checker can call with an input as its argument. It
   runs the forward pass on that input in counted arithmetic and returns whether the network's answer is the
   right one, at the price of one forward pass per call. The library proves that when it returns yes, the
   network of point 1 answers that input correctly (`Check`, `CountedCheck`, `CountedGeneral`,
   `CountedGeneralSound`, `Soundness`). Which inputs a checker calls it on is fixed by the checker's own code.
   The worked example calls it on every input, which is brute force.
4. Arithmetic on ranges (interval arithmetic), since 3 December 2026. A range is a lower and an upper bound of
   a number that is not known exactly. The rules say how ranges combine. For example, if x is in [a, b] and y
   is in [c, d], then x + y is in [a + c, b + d]. There is such a rule for a difference, a product with a
   number, a product of two ranges, a maximum, the ReLU and the exponential. A checker may call them as counted
   operations, at the price of the additions and comparisons they are made of (`RangeOps`), and each comes with
   its proof (`Ranges`). They are rules of arithmetic: none of them takes a network, a task or a group of
   inputs. The list is under [Arithmetic on ranges](#arithmetic-on-ranges).

Everything else the agent builds itself. The library offers it nothing about its network for a group of inputs.
There is no rule that follows a network with ranges, no box or tree of inputs, no symmetry lemma, no product of
weight matrices and no bound on a softmax row. Such rules exist in the library for another experiment, so a
proof that mentions a constant the run does not show is accepted but not counted. In the linear run, for
example, the agent proved four lemmas of its own (linearity of the network, a separable margin, a lemma for
boxes of inputs and counted matrix products) before its first scored proof.

The three runs in the tables below were made before point 4 existed: the linear and the attention run had no
arithmetic on ranges at all, and the recurrent run had something else instead, a ready-made rule for one cell
(see [Networks on real inputs](#networks-on-real-inputs-the-mathematics-about-the-inputs)). To compare like
with like they are being run again on the footing above (`linear-max4-ptl-3`, `attn-max4-ptl-2`,
`rnn-2nd-argmax3-real-ptl-2`), and the tables will follow.

Every operation with its price, what the prompt carries, and what a run on real inputs is given about its
inputs are under [More implementation details](#more-implementation-details).

## Results

The Lean files, manifests and receipts of the proofs in the tables below are in [`proofs/`](proofs/).

### Experiment 1: Linear

#### Linear max of 4

##### Architecture and training

- Sizes: 64 tokens, 4 slots per input, width 8.
- Weights: three matrices and no biases: an embedding (8 × 64), a hidden matrix (8 × 8) and an unembedding
  (64 × 8). The embedding takes the sum of the four tokens' one-hot vectors, and there is no nonlinearity.
- Task: output the largest of the four tokens.
- Inputs: four tokens, each uniformly random from 0 to 63, drawn fresh at every step.
- Loss and optimiser: cross-entropy with AdamW (learning rate 0.001, betas 0.9 and 0.999, weight decay 0.01),
  batch 1,024, float32.
- Starting weights: uniform in ±1/√k, where k is the number of inputs to the matrix (64 for the embedding, 8
  for the other two).
- Stopping: a fixed 80,000 steps, where the accuracy had levelled off (seed 0 on 200,000 sampled inputs: 99.77%
  at 40,000 steps, 99.81% at 80,000).
- Networks: ten, from seeds 0 to 9, about 3 minutes each. They give the largest token on 99.78% to 99.84% of
  all 64⁴ inputs. The run is on seed 0, which is right on 16,743,886 of the 16,777,216 inputs (99.80%).

##### Price, runtime, agent, internet, inference

- Price: $37.42 for the run (one discovery round, four proof rounds and the reading of the checker), $35.38
  for the six scaling sessions after it.
- Runtime: 2 h 34 min for the run's six sessions, 1 h 29 min for the six scaling sessions. Both include the
  Lean service's checks, which run inside the sessions.
- Agent: Claude Fable 5.1 (`claude-fable-5-1`), thinking effort extra high (Claude Code's `--effort xhigh`).
- Agent tools: `run_python` (runs Python in a sandbox, with the network's weights), `lean_check` (compiles a
  Lean module against the network's protected modules), `read_file` and `search_library` (read the workspace
  and search the Lean library the run offers), `submit_candidate` (hands a checker and its soundness proof to
  the Lean service, which checks and scores it), and in the proof rounds `research_write` and
  `research_list` (a research folder kept across sessions).
- Hyperparameters: money cap $30 a round and $180 a run; 5 rounds (1 discovery, 4 proof) of at most 60
  minutes; per session 60 Lean compiles, 40 Python runs and 4 submissions. The scaling sessions had 30 to 90
  minutes and $10 to $30 each.
- Internet: not used (Claude Code's own tools are switched off, so there are no web tools, and the agent's
  Python runs with the network blocked).
- Inference: not counted (the pipeline does not record how often the agent's Python ran the network).

##### Scores

On seed 0, from the Lean service's receipts. For this network B = 11,257,513,024 and c = 671, and the network
is right on 16,743,886 inputs. The table starts at round 3 because that is the first round in which the agent
submitted an actual compact proof. The previous rounds were used for discovery, "proofs" in Python and general
lemmas in Lean, which were useful for the proofs.

| Proof | Round | Accuracy lower bound | Length (% of brute force) | B / length | R |
| --- | ---: | ---: | ---: | ---: | ---: |
| Brute force (the network itself) | | 99.80% | 100% | 1 | 1 |
| Tree.D | 3 | 94.39% | 0.264% | 379 | 17.6 |
| TreeP.D | 4 | 98.47% | 0.615% | 162 | 51.4 |
| TreeQ.D, locked | 5 | 99.41% | 0.820% | 122 | 82.4 |

##### Evaluation

While we have given the Pareto frontier above, we now want to evaluate the proofs in more detail. We want to
understand in detail what the proofs understood about the structure present in these networks and what they
used. Moreover, we want to distinguish between mere inference optimisation and understanding that is
"mechanistic". Most importantly, we want to compare what the agent handed in as a proof with the best known
proof, which mixes ideas from Louis Jaburi's tutorial notebook
([LouisYRYJ/Proof_based_approach_tutorial](https://github.com/LouisYRYJ/Proof_based_approach_tutorial)) with
ideas of the author, worked out with Claude. There is also a distinction to make between the ideas the agent had,
which we read from the run's records (the notes it kept in its research folder in every round, the candidate
proofs it described there with costs estimated in Python, and the transcripts of its sessions), and the ones the
agent actually submitted in Lean. All the proofs the agent handed in in the 5 rounds are based on the same three
ideas:

**1. Linearity.** The embedding adds up the one-hot vectors of the tokens x = (x₁, x₂, x₃, x₄), and there is no
nonlinearity, so each output's score is a sum of four entries of one 64 × 64 table, computed once:

$$s_j(x) = \sum_{i=1}^{4} M_{j, x_i}, \qquad M = ULE$$

**2. Boxes.** If m is the largest token of x, the network is right when m beats every other answer j, that is,
when every margin is positive. By linearity the margin is a sum of one part per token, with
$D_j(t) = M_{m,t} - M_{j,t}$:

$$\mathrm{margin}_j(x) = s_m(x) - s_j(x) = \sum_{i=1}^{4} D_j(x_i)$$

A box is a set of inputs with largest token m, given by a set of allowed tokens $T_i$ for each position. Since
each part depends on one position only, the smallest margin in the box is the sum of the smallest parts:

$$\min_{x \in \mathrm{box}} \mathrm{margin}_j(x) = \sum_{i=1}^{4} \min_{t \in T_i} D_j(t)$$

If this is positive for all 63 competitors, every input in the box is right, and no input's margin is computed. For
example, with $T_1 = \lbrace 30, 31, 32 \rbrace$, $T_2 = \lbrace 10, 11 \rbrace$, $T_3 = \lbrace 40 \rbrace$ and
$T_4 = \lbrace 5 \rbrace$, the worst case against 43 is −0.14 − 0.76 + 8.03 − 0.70 = 6.43, from the input (32, 10,
40, 5). A box holds the product of its set sizes in inputs, but with each set's minimum stored, its test adds only
four numbers per competitor.

**3. A tree of boxes.** All 16.8 million inputs are split into boxes: by m, by the first position that holds m,
and by ranges of tokens cut finely near m, where the parts change quickly and the network's mistakes are, and
coarsely far below.

The three proofs differ only in where the tree cuts: by a fixed rule (Tree.D), by a list of cuts for each m
(TreeP.D), and by finer lists from a search on the weights (TreeQ.D).

For comparison, three proofs that are not the agent's:

| Proof | Accuracy lower bound | Length (% of brute force) | B / length | R |
| --- | ---: | ---: | ---: | ---: |
| Pure convexity | 71.55% | 0.0051% | 19,620 | 3.5 |
| Convexity, bad tokens fixed | 99.80% | 0.190% | 527 | 527 |
| Best known proof (Ref.D) | 99.80% | 0.0067% | 14,864 | 14,864 |

They use three further ideas:

**4. Convexity.** Let x have largest token m, k copies of it, and other tokens a₁, …, a_r with r = 4 − k. By
linearity its margin is the average of the margins of pure inputs, each made of the k copies of m and r copies of
one token a:

$$\mathrm{margin}_j(x) = \frac{1}{r}\sum_{i=1}^{r} P_j(a_i), \qquad P_j(a) = k \cdot D_j(m) + r \cdot D_j(a)$$

So a token a is good when $P_j(a) > 0$ for every competitor j, and every input whose other tokens are all good is
right. Pure convexity is this alone: about 6,000 pure inputs settle 71.7% of the right inputs, and it misses the
inputs that contain a bad token. Fixing each bad token and testing again covers every right input with convexity
alone, at R 527, 6.4 times the agent's best.

**5. Symmetry.** The scores depend only on how often each token occurs, $c_t(x)$, not on the order:

$$s_j(x) = \sum_{t=0}^{63} c_t(x) \cdot M_{j,t}$$

So one test covers every ordering of an input or a box: the 16.8 million inputs are only 766,480 multisets.

**6. Only neighbours compete.** For given m and k, a competitor j is safe when even its worst case loses:

$$k \cdot D_j(m) + (4-k) \cdot \min_{t \lt m} D_j(t) > 0$$

A safe competitor loses on every input of that class and needs no further test. Here only about 3 of the 63
competitors per m and k are not safe, mostly tokens just above and just below m.

Ref.D combines ideas 1, 2 and 4 to 6, with the bad tokens of convexity fixed and tested again, so that every right
input is covered. Four of its ten Lean modules are the agent's, unchanged.

**What the agent had but did not finish.** Its notes contain ideas 5 and 6, but not 4:

- Symmetry: its round 1 candidates c001 and c002 are boxes of multisets with fewer competitor checks, estimated
  at 0.43 and 3.24 million operations for every right input. It built neither: c001's plan was too large for the
  plan budget, and both need a Lean proof that counts the orderings of a multiset box.
- Only neighbours compete: in round 4 it designed testing each competitor once at the root of a subtree, since
  only about 7 competitors per subtree come close, estimated at 8.6 times fewer operations and R about 200, and
  judged that the soundness proof needs about one session. Round 5 refined the plan instead.
- Convexity: it appears nowhere in its notes, code or session transcripts.

Every session ended early by the agent's choice, and the run used about a fifth of its budget.

### Experiment 2: Attention

#### Attention max of 4

##### Architecture and training

- Sizes: 64 tokens, 4 slots per input, width 32.
- Weights: seven matrices and no biases: a token embedding (64 × 32), a position embedding (4 × 32), the query,
  key and value matrices (32 × 32 each), an output matrix (32 × 32) and an unembedding (32 × 64). One layer with
  one attention head and nothing else: no MLP and no layer norm. The last position attends to all four
  positions, and the output is read there. This is the network of Gross et al.
- Task: output the largest of the four tokens.
- Inputs: four tokens, each uniformly random from 0 to 63, drawn fresh at every step.
- Loss and optimiser: cross-entropy on the output at the last position, with AdamW (learning rate 0.001, betas
  0.9 and 0.999, weight decay 0.01), batch 512, float32.
- Starting weights: uniform in ±1/√k, where k is the matrix's first dimension (64 for the token embedding, 4 for
  the position embedding, 32 for the others).
- Stopping: a fixed 4,000 steps.
- Networks: ten, from seeds 0 to 9, 1 to 2 minutes each. They give the largest token on 99.970% to 99.998% of all
  64⁴ inputs. The run is on seed 0, which is right on 16,775,920 of the 16,777,216 inputs (99.992%); the 1,296
  inputs it gets wrong are exactly those whose tokens are all 5 or less.

##### Price, runtime, agent, internet, inference

- Price: $89.42 for the run (one discovery round, four proof rounds and the reading of the checker), $52.15
  for the seven scaling sessions after it.
- Runtime: 4 h 5 min for the run's six sessions, 2 h 28 min for the seven scaling sessions. Both include the
  Lean service's checks, which run inside the sessions.
- Agent: Claude Fable 5.1 (`claude-fable-5-1`), thinking effort extra high (Claude Code's `--effort xhigh`).
- Agent tools: `run_python` (runs Python in a sandbox, with the network's weights), `lean_check` (compiles a
  Lean module against the network's protected modules), `read_file` and `search_library` (read the workspace
  and search the Lean library the run offers), `submit_candidate` (hands a checker and its soundness proof to
  the Lean service, which checks and scores it), and in the proof rounds `research_write` and
  `research_list` (a research folder kept across sessions).
- Hyperparameters: money cap $40 a round and $200 a run; 5 rounds (1 discovery, 4 proof) of at most 90
  minutes; per session 60 Lean compiles, 40 Python runs and 4 submissions. The scaling sessions had 30 to 90
  minutes and $10 to $30 each.
- Internet: not used (Claude Code's own tools are switched off, so there are no web tools, and the agent's
  Python runs with the network blocked).
- Inference: not counted (the pipeline does not record how often the agent's Python ran the network).

##### Scores

On seed 0, from the Lean service's receipts. For this network B = 220,771,393,664 and c = 13,159, and the network
is right on 16,775,920 inputs. The table starts at round 3 because that is the first round in which the agent
submitted an actual compact proof. The previous rounds were used for discovery, "proofs" in Python and general
lemmas in Lean, which were useful for the proofs. All eight proofs certify every input the network gets right,
so for each of them R = B / length.

| Proof | Round | Accuracy lower bound | Length (% of brute force) | B / length | R |
| --- | ---: | ---: | ---: | ---: | ---: |
| Brute force (the network itself) | | 99.99% | 100% | 1 | 1 |
| Checker.D, window 2 everywhere | 3 | 99.99% | 0.00563% | 17,755 | 17,755 |
| Checker.D, windows from the plan | 3 | 99.99% | 0.00474% | 21,098 | 21,098 |
| Checker2.D | 4 | 99.99% | 0.00387% | 25,845 | 25,845 |
| Checker3.D | 4 | 99.99% | 0.00331% | 30,223 | 30,223 |
| Checker4.D | 4 | 99.99% | 0.00313% | 31,905 | 31,905 |
| Checker5.D | 5 | 99.99% | 0.00305% | 32,820 | 32,820 |
| Checker6.D | 5 | 99.99% | 0.00281% | 35,535 | 35,535 |
| Checker7.D, locked | 5 | 99.99% | 0.00279% | 35,851 | 35,851 |

##### Evaluation

As for the linear network, we compare what the agent handed in with the best known proofs, and we separate the
ideas it had, read from the run's records, from what it submitted in Lean. All eight proofs rest on the same three
ideas, in place from round 3 on:

**1. The three paths.** The output is read at the last position, which attends to all four. As in
[Gross et al.](https://arxiv.org/abs/2406.11779), the score of answer j splits into the direct path of the last
token and, for each position, the OV circuit's value of that position's token, weighted by the attention the QK
circuit gives it:

$$s_j(x) = \mathrm{dir}_j(x_4) + \sum_{i=1}^{4} w_i(x) \cdot \mathrm{OV}_{i, x_i, j}$$

Here the weights $w_i(x)$ are the softmax of the four positions' QK scores for the query $x_4$.

**2. Groups with an exact test.** The inputs are grouped by their last token, their largest token m and the last
position that holds m. Multiplying the lead of m over a competitor j by the softmax denominator $Z(x)$ turns it into
a sum of one term per position, each depending on that position's token alone:

$$Z(x) \cdot (s_m(x) - s_j(x)) = \sum_{i=1}^{4} T_{j,i}(x_i)$$

Since $Z(x)$ is positive, the worst input of a group takes each position's worst token, so the test of a group is
exact, as the box test is for the linear network.

**3. A window near the largest token.** Tokens within $W_m$ of m are handled one by one; smaller tokens share one
bound, from running maxima and minima. The plan gives $W_m$: 2 for ten values of m, 1 for the others.

The proof costs about 2,460 operations for each pair of last token and largest token, over 2,079 pairs, plus about
0.8 million for its tables. The scaling sessions after the run proved in Lean that this cost grows like V³ against
brute force's V⁵, like n² against 64ⁿ, and like d³ against d². The d³ comes from one table product, $W_V W_O$;
multiplying in another order would make it d².

**Understanding and inference optimisation.** The method is already in round 3's proofs; rounds 4 and 5 only made
its arithmetic 1.7 times cheaper. The understanding is the mechanism of Gross et al., which on this network holds
from token 6 up. With $a_q(i, t)$ the attention score of token t at position i for the query q, and
$\mathrm{OV}_{i,t}$ what attending to it adds to the scores, for every q, i and every t ≥ 6:

$$a_q(i, t+1) - a_q(i, t) \ge 0.67$$

$$\mathrm{OV}_{i,t,t} > \max_{j \ne t} \mathrm{OV}_{i,t,j}$$

So the largest token draws the most attention and the head copies it, which is what the window rests on. The
copying fails exactly for the tokens 0 to 5, where all of the network's mistakes are. The locked checker reads every
number from the weights; its only literal is n = 4.

**Against the known proofs.** Gross et al.'s cubic proof uses the same three paths (QK: EQKE, EQKP; OV: EVOU, PVOU;
direct: EU) but rests on convexity: attention weights are nonnegative and sum to 1, so

$$\min_i v_i \le \sum_i w_i(x) \cdot v_i \le \max_i v_i$$

It checks only pure sequences (the largest token, the query and copies of one other token) and bounds every other
input by them, pessimising positions: equal tokens are taken to sit together, and the attention is bounded by two
extreme orderings. On its own networks the paper reports 95.3%.

The agent's proof instead bounds a group $G = S_1 \times \dots \times S_4$ exactly, with each position's own QK and
OV terms:

$$\min_{x \in G} Z(x) \cdot (s_m(x) - s_j(x)) = \sum_{i=1}^{4} \min_{t \in S_i} T_{j,i}(t)$$

It computes this exactly for tokens near m and bounds it for the rest, with nothing pessimised. Both proofs are of
order V³ n², so neither is sub-cubic.

Their sub-cubic proofs avoid the loop over a third token: tokens far enough below the largest one are bounded
together through a gap, and the QK circuit is replaced by a low-rank approximation with an error bound.

| Proof | Accuracy lower bound | Length (% of brute force) | B / length | R |
| --- | ---: | ---: | ---: | ---: |
| Gross et al.'s cubic proof | 97.29% | 0.00255% | 39,256 | 36.9 |
| Gross et al.'s sub-cubic proof | 78.57% | 0.00052% | 193,798 | 4.67 |
| Checker7.D (the agent's) | 99.99% | 0.00279% | 35,851 | 35,851 |

- Cubic: our Lean version of their proof (library entry 7). It certifies as many inputs as their code, is about 9%
  shorter than the agent's proof, and misses 2.7% of the right inputs, so its R is 36.9 against 35,851.
- Sub-cubic: our Lean version (library entry 9) of the best of their 100 configurations, with their step 4 made
  sound (as published it is not sound on 36 of the 100 here). It is about 5.4 times shorter than the agent's proof
  but misses 21% of the right inputs, so its R is 4.67.

**What the agent had but did not finish.** From its notes:

- One far exponential factor per wrong answer over all positions: about 260,000 fewer operations, but the group with
  m = 37 then fails unless its window is 2.
- No exact window for five values of m: about 80,000 fewer.
- A bigger cut, it noted, needs a new idea for the near terms (756 operations per pair) and for the flag sums (570
  per pair), and sharing work across last tokens is blocked because the direct path and the exponential factors
  depend on the last token.

No proof better than the agent's is known for this network, so how far it is from the best is open.

### Experiment 3: Recurrent (AlgZoo)

#### Second-largest of 3

##### Architecture and training

- Sizes: 3 numbers per input and 4 hidden units.
- Weights: three matrices and no biases, 32 weights in all: an input matrix (4 × 1), a recurrent matrix (4 × 4)
  and a readout (3 × 4). A ReLU RNN: the hidden state starts at 0; at each step the new state is the ReLU of the
  number times the input matrix plus the recurrent matrix times the old state; after the third number the readout
  gives the three outputs.
- Task: output the position of the second-largest of the three numbers.
- Inputs: three real numbers, each drawn independently from the standard normal, as AlgZoo trains and scores the
  network. There are infinitely many inputs, so a proof bounds a probability and not a count of inputs. For
  counting, each number's line is cut into 1,024 slices of equal probability, and a cell is one slice per number.
  The 1,024³ = 1,073,741,824 cells are equally likely. A cell counts only if the network is right on every real
  input in it, so n counted cells prove

$$P(\mathrm{right}) \ge \frac{n}{1024^3}$$

- The cut points between the slices are not rational. The weights carry a table of rational bounds of them
  (2 × 1,023 numbers), which the Lean service tests in exact arithmetic before a run. More is under
  [Networks on real inputs](#networks-on-real-inputs-the-mathematics-about-the-inputs).
- Training: by ARC for [AlgZoo](https://github.com/alignment-research-center/alg-zoo), not by us: AdamW for 2²⁰
  steps of 1,024 normal inputs. The weights are ARC's published ones, as Mech-Interp-Agent-level1's model
  rnn-b carries them (sha256 in [`models/rnn-2nd-argmax3-real/algzoo/README.md`](models/rnn-2nd-argmax3-real/algzoo/README.md)).
- Networks: five, ARC's seeds 0 to 4. The accuracy of such a network is sampled, not counted: on 16,777,216 drawn
  inputs they are right on 75.12% to 98.45%. The run is on seed 0, which is right on 98.451% (standard error
  0.003%; ARC states 98.5%).
- What a count of cells can reach: about 97.4% of the cells are right at every point (estimated in floats on
  200,000 drawn cells). The network's errors cut through about 1.7% of the cells, and 0.88% have an end slice, which
  is unbounded, or two numbers in one slice, where the order of the two is open.

##### Price, runtime, agent, internet, inference

- Price: $68.80 for the run (one discovery round, four proof rounds and the reading of the checker).
- Runtime: 4 h 34 min for the run's six sessions, including the Lean service's checks, which run inside the
  sessions. Scoring the five scored proofs took 1 h 06 min of it: the service ran the checkers at about 0.85
  million operations a second. A fault kept them from running as machine code, which is several times faster;
  it is fixed since.
- Agent: Claude Fable 5.1 (`claude-fable-5-1`), thinking effort extra high (Claude Code's `--effort xhigh`).
- Agent tools: `run_python` (runs Python in a sandbox, with the network's weights), `lean_check` (compiles a
  Lean module against the network's protected modules), `read_file` and `search_library` (read the workspace
  and search the Lean library the run offers), `submit_candidate` (hands a checker and its soundness proof to
  the Lean service, which checks and scores it), and in the proof rounds `research_write` and
  `research_list` (a research folder kept across sessions).
- Hyperparameters: money cap $40 a round and $200 a run; 5 rounds (1 discovery, 4 proof) of at most 90
  minutes; per session 60 Lean compiles, 40 Python runs and 4 submissions.
- Internet: not used (Claude Code's own tools are switched off, so there are no web tools, and the agent's
  Python runs with the network blocked).
- Inference: not counted (the pipeline does not record how often the agent's Python ran the network).
- Given more than the other two runs: this run's prompt named the task in words, and the run had a ready-made
  rule for one cell (see [Networks on real inputs](#networks-on-real-inputs-the-mathematics-about-the-inputs)).
  The locked proof does not call that rule. Runs since then get neither; they get arithmetic on ranges instead
  (see [What the agent is given](#what-the-agent-is-given)).

##### Scores

On seed 0, from the Lean service's receipts. Here brute force is the rule for one cell called on every cell, so
c = 154 is the price of one cell and B = 165,356,242,974. The count that the reward calls right is the sampled
accuracy times the number of cells, 1,057,111,616. Round 1 was used for discovery and round 2 for two lemmas and
the checker's code; the first scored proof came in round 3. No proof certifies every right cell, and each right
cell left out costs c, so R is far below B / length.

| Proof | Round | Accuracy lower bound | Length (% of brute force) | B / length | R |
| --- | ---: | ---: | ---: | ---: | ---: |
| Brute force (the rule for one cell on every cell, never run) | | about 69% | 100% | 1 | 1 |
| BoxChk.D, plan down to side 32 | 3 | 67.89% | 0.0160% | 6,260 | 3.27 |
| BoxChk.D, plan down to side 16 | 3 | 81.44% | 0.114% | 876 | 5.84 |
| BoxChk.D, plan down to side 8 | 4 | 89.95% | 0.601% | 166 | 11.0 |
| BoxChk.D, second ReLU bound | 4 | 90.86% | 0.488% | 205 | 12.4 |
| BoxChk.D, tests placed by level, locked | 5 | 94.14% | 0.750% | 133 | 19.8 |

Brute force is a weak yardstick here. The rule for one cell accepts about 69% of the cells (estimated on 200,000
drawn cells), so calling it on every cell would certify about 69%, not the network's 98.45%.

##### Evaluation

As for the other networks, we separate the ideas the agent had, read from the run's records, from what it
submitted in Lean. All five scored proofs are one checker, `Candidate.BoxChk.D`, with different plans and two
versions of one bound. They rest on four ideas:

**1. The closed form.** A lemma of round 2 says that the network's graph computes the recurrence above on real
inputs. It is derived from the protected graph for any weights of the right shapes. Every later proof builds on
it.

**2. Boxes of cells with affine bounds.** A box is a range of slices for each of the three positions, so it is a
block of cells and, in real numbers, a box with rational corners taken from the table. Where the three ranges do
not overlap, the order of the three numbers is the same on the whole box, and its label is the position of the
middle range. On the box, the test carries each hidden unit as a linear function of the three inputs plus an
error known only by its range:

$$h = c_0 x_0 + c_1 x_1 + c_2 x_2 + e, \qquad e_{lo} \le e \le e_{hi}$$

A sum of such forms is again one. Plain ranges for each unit would lose how the units depend on the same
inputs; the linear part keeps it. The test passes when the lower end of the label's output minus each other
output is above 0 on the box. One test costs 734 operations, whatever the box's size.

**3. A bound for the ReLU.** For a unit whose value z before the ReLU has the range [z_lo, z_hi] on the box:

- if the unit is off on the whole box (z_hi ≤ 0), its form is 0;
- otherwise the form of z is kept, and where the unit can switch (z_lo < 0) the upper error is raised by −z_lo,
  since z ≤ relu(z) ≤ z − z_lo.

From the fourth proof on there is a second choice: when the range lies mostly below 0 (z_lo + z_hi ≤ 0), the unit
becomes the constant 0 with the error range [0, z_hi]. With it and a slightly changed plan, the fourth proof
certified 0.9 points more than the third at a shorter length. So a box can pass although units switch inside it.

**4. A tree of boxes, with the tests placed by a plan.** The checker halves boxes along their longest side,
starting from all inner slices. A box that passes counts all its cells at once, and only if no box around it
passed before. Its code cannot see a test's result (the counted language has no branching), so where to test and
where to split is fixed in advance by the plan. In the first four proofs the plan is 6 numbers: from which size on
to test, down to which size to split, and how far from a tie a box has to be for each. The locked proof's plan is
55 numbers, five thresholds for each of 11 sizes of box, set from pass rates measured in Python: test a box when
its ranges are far enough apart for its size, and below a box that was already tested with a wide gap, test again
only within a band of gaps. It makes 1,690,224 tests and counts 753,782 boxes. The 2,622 largest, up to 64 slices
a side, hold 55% of all cells; the 555,422 smallest, with 3 or 4 slices on their longest side, hold 3%.

**Understanding and inference optimisation.** The proof uses what holds for any ReLU network without biases: a
linear function plus a bounded error stays one under sums and under the bound for the ReLU, and the label depends
only on the order of the inputs. It does not use how this network computes the second-largest. Where the tests
are placed is inference optimisation: the thresholds come from measured pass rates.

**Where the other cells are.** The locked proof leaves 5.86% of the cells (62.9 million). 0.88% can never count
(an end slice, or two numbers in one slice). About 1.7% are not right at every point. About 3.3% are right
everywhere and not reached; they lie where two of the numbers are close.

**Checked after the run.** We audited the locked proof ourselves:

- No `sorry`, and only Lean's three standard axioms. The Lean service builds the statement itself and has the
  kernel accept the agent's theorem as a proof of exactly that statement.
- Checked again on a second machine (Linux): accepted, with the same count.
- A Python re-implementation written from the Lean source gives the same count (1,010,835,746 cells) and the
  same bill.
- 24,121,024 real inputs placed in the 753,782 counted boxes, with a plain float forward pass: none answered
  wrongly.

The reading of the locked checker found it clean: every number it compares comes from the weights through charged
operations, and its literals are sizes (4, 16, 12, 3 and the recursion's depth limit). Its last-bits test holds:
with the last bits of the weights changed at 2⁻²⁰ the count moves by less than 0.0002%, and at 2⁻¹⁶ by less than
0.003%.

What rests on more than the kernel, as in every run whose checker the service runs: the count comes from compiled
Lean, and so does the test of the table. The theorem is about the network in exact arithmetic, with ARC's float32
weights read as exact numbers.

**Against known proofs.** No compact proof of this network is known. Its exact accuracy on the normal, 98.455%,
has been computed as a sum of solid angles over the 252 cones its weights cut space into, which is not a proof in
Lean.

**What the agent had but did not finish.** From its notes, together about 1.2 points:

- a cheaper test, about 500 operations instead of 734;
- boxes inside a box that reuse the larger box's forms (about 4 million cells more);
- the end slices, with boxes that are open to one side (about 6 million cells more);
- a third choice for the ReLU bound (about 3 million cells more).

The five sessions of the rounds all ended early by the agent's choice (after 43 to 62 of 90 minutes), and the run
used about a third of its budget. The check of the locked proof took 25 minutes of its round.

## More implementation details

### The counted language

Every operation a checker can use on the network's numbers, with its price.

| Operation | What it does | Price |
| --- | --- | ---: |
| `weight` | entry i of a named weight | free (the weights are charged once, 1 each, which is E) |
| `weightShape`, `weightSize` | the shape of a weight and its number of entries | free |
| `cert`, `certSize` | number i of the certificate, and how many it holds | free (charged once, 1 per number) |
| `lit` | a numeral as a number | 1 |
| `zero` | the number 0 | free |
| `add`, `sub`, `neg` | sum, difference, negation | 1 each |
| `muladd` | acc + a·b | 1 |
| `min`, `max` | the smaller and the larger of two numbers | 1 each |
| `lt`, `le`, `eq` | compare two numbers | 1 each |
| `exp` | a lower and an upper bound on exp(a) | 3 |
| `selectV` | choose between two numbers by a comparison's result | 1 |
| `bnot`, `band`, `bor` | not, and, or on comparison results | 1 each |
| `btrue`, `bfalse` | the two constant truth values | free |
| `countB`, `nscale` | turn a comparison's result into a count of 1, or of a fixed k | free |
| `nzero`, `nsucc`, `nadd`, `nofNat` | counts (zero, plus one, a sum, a fixed number) | free |
| `charge` | add to the bill | what it adds |
| `fail` | stop and certify nothing | |
| `single`, `gsingle` | the ready-made rule, for linear and for general networks | c |
| `radd`, `rsub`, `rscale`, `rrelu`, ... | arithmetic on ranges, made of the operations above (since 3 December 2026) | 1 to 10, the sum of their operations |

There is no division, no square root and no logarithm. A product is `muladd` from zero, and ReLU is `max` with
zero. Loops and indexing are ordinary Lean and free, and they can never see a number of the network.

### Networks on real inputs: the mathematics about the inputs

A network whose inputs are real numbers (independent, each standard normal) has infinitely many inputs. A proof
then bounds a probability, and the agent is also given how a count is turned into one. This part is about the
normal distribution only. It is the same for every such network and says nothing about the weights.

- Slices. Φ(x) is the probability that a standard normal number is below x. The cut points q_1 < ... < q_1023
  are where Φ(q_j) = j / 1024, so each of the 1,024 slices between them has probability 1/1024.
- Cells. A cell is one slice per input. The inputs are independent, so with 3 inputs a cell has probability
  1/1024³.
- Counting. Cells do not overlap. If the network answers every input of n cells correctly, then
  P(right) ≥ n / 1024³. This is the theorem a soundness proof ends with (`cellsBound_of_le`).
- The table. The cut points are not rational, so the weights carry a lower and an upper bound of each, lo_j
  and hi_j, and the service tests the table in exact arithmetic before a run. For a number x of slice j this
  gives a range with rational ends (`WithinTable.lo_lt`, `WithinTable.le_hi`):

$$lo_j < x \le hi_{j+1}$$

The run shows this as `SpecReal`, `CorrectReal`, `CellCount`, `Bins`, `BinTables`, `CutPoints`, `NormalTable`,
`QuantileTest`, `TaskReal`, `TaskRealDef` and `SemanticsReal`. The proofs about the normal distribution behind
the counting theorem are not shown and not needed. The agent may prove the bound on the probability any other
way.

The accuracy of such a network is itself an estimate: it is measured on 16,777,216 drawn inputs, where a network
on tokens is counted on every input.

The first run on real inputs (rnn-2nd-argmax3-real-ptl-1, 3 December 2026) was given one thing more: a ready-made
rule for one cell. A checker called it with a cell and got back whether the network is right on the whole cell,
at a price of 154. Inside, the rule bounds every operation of the network over the cell by a range, which is
interval arithmetic applied to this network. The run was shown the rule's outer layer (how a cell becomes a box
of numbers, and the proof of that step) and one sentence on what it does. The rules for ranges themselves, and
their proofs, were hidden inside it. The run's locked checker does not call the rule.

That was the wrong way round: the part about the network was supplied and the general part was not. Runs since
then get the general part (point 4 of [What the agent is given](#what-the-agent-is-given)) and no rule for a
cell. The Lean service refuses to score a checker that calls it, and the worked example goes through every cell
with a test that accepts none. Brute force on real inputs is therefore a price and not a supplied proof: B is
every cell at 154, as before, so lengths as a percentage of brute force compare between the two footings.

### Arithmetic on ranges

What every run is given since 3 December 2026, on tokens and on real inputs. For a number x in [a, b] and a
number y in [c, d]:

| Rule | Range of the result | Counted operation | Price |
| --- | --- | --- | ---: |
| x + y | [a + c, b + d] | `radd` | 2 |
| x − y | [a − d, b − c] | `rsub` | 2 |
| −x | [−b, −a] | `rneg` | 2 |
| w · x, for a number w | [min(wa, wb), max(wa, wb)] | `rscale` | 4 |
| z + w · x | the two rules above, one after the other | `rmuladd` | 6 |
| x · y | the smallest and the largest of ac, ad, bc, bd | `rmul` | 10 |
| max(x, y), min(x, y) | [max(a, c), max(b, d)], [min(a, c), min(b, d)] | `rmax`, `rmin` | 2 |
| max(x, 0), the ReLU | [max(a, 0), max(b, 0)] | `rrelu` | 2 |
| exp(x) | [a lower bound of exp(a), an upper bound of exp(b)] | `rexp` | 6 |
| is x < y for sure? | b < c | `rlt` | 1 |

Each counted operation is written from the operations of [The counted language](#the-counted-language), so its
price is theirs and nothing new is trusted. Each rule is proved for real numbers with rational ends
(`InRange.add`, `InRange.scale`, ...). Both files, `RangeOps.lean` and `Ranges.lean`, are pasted into every
prompt.

What is not given is any use of these rules on the network: which numbers to carry as ranges, over which group
of inputs, and how to keep the ranges tight. In the first run on real inputs that was the agent's own work as
well: it did not use plain ranges but linear forms with an error range, which keep how the units depend on the
same inputs. The decision is recorded in
[`docs/decisions/ranges-for-every-run.md`](docs/decisions/ranges-for-every-run.md).

### What the prompt carries

- Section THE NETWORK. The network's PyTorch class as source, its sizes, the number of inputs it answers
  correctly, E and B.
- Section WHAT A PROOF IS. The interface of the network's protected Lean module and the specification
  `Spec.lean`, whole.
- Section WHAT A PROOF COSTS. The theorem a checker has to satisfy, the counted language (`Counted.lean` whole,
  `CountedOps.lean` as the run's excerpt), since 3 December 2026 the two files on ranges (`RangeOps.lean`,
  `Ranges.lean`, whole), and one worked example, whole.
- The score, the receipts of its earlier submissions and its own notes from earlier rounds.

### The prompt

Every session of a run gets a system prompt and one message. Python
([`core/open_lane/prompt.py`](core/open_lane/prompt.py)) builds the message from templates in
[`core/agent/prompts/`](core/agent/prompts/), the same for every model. Their slots, written `{...}`, are filled in for the run.
Part 1 of a template is the same in every round that uses it; part 2 is rebuilt each round from the run's archive.
The message of each session:

| Session | Round | Message |
| --- | --- | --- |
| Discovery | 1 | [`open_lane_discovery_v2.md`](core/agent/prompts/open_lane_discovery_v2.md) |
| Formalization | 2 to 5 | [`open_lane_formalization_v2.md`](core/agent/prompts/open_lane_formalization_v2.md) |
| The reading | 6 | part 1 of [`open_lane_v7.md`](core/agent/prompts/open_lane_v7.md), then [`open_lane_code_review.md`](core/agent/prompts/open_lane_code_review.md) |
| Scaling proofs (optional) | after the run | part 1 of `open_lane_v7.md`, then [`open_lane_scaling_frame_v1.md`](core/agent/prompts/open_lane_scaling_frame_v1.md) with a part for the kind of session ([`open_lane_scaling_part_general_v1.md`](core/agent/prompts/open_lane_scaling_part_general_v1.md) or [`open_lane_scaling_part_size_v1.md`](core/agent/prompts/open_lane_scaling_part_size_v1.md)); the first sessions got [`open_lane_scaling_step_v1.md`](core/agent/prompts/open_lane_scaling_step_v1.md) |

A run's folder keeps every message as it was sent, in `round_k/prompt.md`. Below, lines longer than 110
characters are wrapped.

The system prompt of a proof round:

```text
You are working on a research task with seven tools (lean_check, run_python, search_library, read_file,
submit_candidate, research_write and research_list) and no others. Your files are the research folder
(Research/), which persists between your sessions, and the workspaces the message describes. Use the tools as
the message says and end with the notes the message asks for, in exactly that format.
```

The reading and the scaling sessions have five tools, without the research folder:

```text
You are working on a research task with five tools (lean_check, run_python, search_library, read_file and
submit_candidate) and no others; you have no files of your own. Use the tools as the message says, submit what
you prove, and end with the notes the message asks for, in exactly that format.
```

#### The formalization rounds

The template of rounds 2 to 5, `open_lane_formalization_v2.md`. The two PART lines are not sent.

````text
PART 1: SENT EVERY ROUND

You are proving, in Lean 4 with Mathlib, how accurate a small trained
network is, with a proof that is as cheap as possible to check.

GOAL
We want a machine-checked lower bound on the network's accuracy: a
theorem that it answers at least N of its inputs correctly, and a proof
whose checking is as short as possible. Brute force, checking every
input, is the longest proof. The better you understand how the network
computes, the more checking your proof can skip. Anything you can prove
is allowed: there is no fixed list of argument shapes.

THE PLAN OF THIS RUN
{PHASE_SCHEDULE}

{AFTER_ROUNDS}

THIS PHASE: FORMALIZATION
Your current task is to turn the strongest saved candidates into
accepted Lean results. Inspect the recorded argument and experimental
evidence, identify missing assumptions, develop the checker and its
soundness proof, and submit them: the acceptance service checks the
proof and runs the checker. Use Python when needed for diagnosis,
counterexample searches, or certificate generation. If a candidate
fails, record the reason and revise it or try another. Report only
evaluator-accepted results as verified.

THE NETWORK
An instance of this PyTorch module (its full source):
{MODEL_SOURCE}
Task: {TASK_DESCRIPTION}
Sizes: {SIZE_SETTINGS}.
The network of this session, with the number of inputs it answers
correctly (what a complete proof certifies), E (the cost of reading the
weights) and B (the cost of brute force):
{NETWORKS}

SCORING
{METRIC}
Only a scored proof has a length (next sections). Verified proofs and
lemmas are recorded and do not move the score.

WHAT A PROOF IS
The Lean project CompactCheck defines the network's computation over the
rationals and the reals and what "correct" means (Spec.lean). For every
network the service generates a protected module with the network:
{PROTECTED_INTERFACE}
Your modules import it (and CompactCheck, Mathlib) for `graph` and
`task`, and never mention the weights: what you prove holds for every
weight.

A result has two parts, and you write the first.
1. Soundness, which is mathematics. You write a checker `D` (next
   section) and prove that, whatever the weights, it never counts more
   inputs than the network answers correctly. The service compiles your
   modules in a box, replays every constant through the kernel, and
   accepts the soundness theorem only with the standard axioms (propext,
   Classical.choice, Quot.sound): no sorry, no native_decide.
2. The run, which is arithmetic. The service runs your compiled checker
   on the network's weights, with your certificate and plan, and takes
   the count and the bill from that run. You prove nothing about the
   run and claim no count: in this run there is no instance theorem and
   no theorem of `Target`.
By your soundness theorem the count the run returns is a proved lower
bound on the number of inputs the network answers correctly. A proof
whose soundness theorem the kernel accepts and whose checker runs is
VERIFIED: its count is recorded.

The specification, from Spec.lean:
{SPEC}

WHAT A PROOF COSTS: THE COUNTED LANGUAGE
A verified proof gets a LENGTH only if it is SCORED. For that you write
a checker `D : Checker`: a function of an interpreter `I : Interp` whose
operations are the only way to touch a number of the network. The
service runs D with its own counting interpreter, which charges every
operation. You prove D sound for all weights. Your submission names D,
the soundness theorem and the certificate:

    theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task

The service builds this statement itself, so yours must match exactly.
The run it then makes is `CostM.billed (D Interp.counting) ⟨weights,
cert⟩` on the network's weights and your certificate. If that is
`some (N, L)`, N is the count and L the bill. If it is `none` (the
checker fails), there is no count and the submission is rejected.

Length = L (the bill) + E (the weights, charged once) + the number of
certificate numbers (charged 1 each).

A PLAN steers a checker for free. If your checker needs data you
computed offline that says WHERE to look (which inputs go into which
group, where a loop stops), give it as a plan: natural numbers in the
scored block ("plan": [...]), below 2^32, at most 4 per input plus
10,000, and small: a plan says where to look and holds no copy of the
weights. Its length in a prefix code (an entry v costs
2 x bitlength(v + 1) - 1 bits: 0 costs 1, 63 costs 13) is at most a
quarter of the bits of the network's weights; lean_check with `checker`
and the plan shows both numbers. The checker is then
`D : List Nat → Checker` and reads the plan
as ordinary Lean data, with no charge; turning an entry into a number
for arithmetic goes through `I.lit`, charged 1. A plan is not trusted:
the soundness theorem must hold for every plan,

    theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task

and the service runs `D` on the plan you submit (lean_check takes the
same plan). Data written into D's code counts toward its description
size; data in a plan does not.

The interface a checker is written against, the counting interpreter
with its prices, and the specification lemmas for proofs
(CountedOps.lean):
{COUNTED_OPS}
The counting interpreter's monad and primitives (Counted.lean):
{COUNTED}
{EXTRA_SOURCES}

What a checker may use. The service checks this mechanically and lists
what it refused:
- D's own code may use the interpreter's fields, Lean's structural
  functions on Nat, Bool, List, Array, Option, Prod, Fin and String, your
  own definitions built from these, and the protected graph and task.
- Never Interp.counting, CostM or Q (the counting interpreter is the
  service's to run), the protected weights, the certificate as data, or
  Classical.
- `I.weightShape` and `I.weightSize` (a tensor's shape and data length)
  are free structural reads. A tensor is well formed when its size is
  the product of its shape, and a checker may branch on that concrete
  comparison. Weight shapes and the certificate's size are concrete and
  may be branched on: this is how one checker reads the sizes of the
  network it is run on.
- There is no branching on a truth value `I.B`. It can only become a
  count (`I.countB`: 1 if true; `I.nscale k`: a concrete k if true),
  choose between two numbers (`I.selectV`, charged) or pass through a
  charged gate (`I.band`, `I.bor`, `I.bnot`).
- A count `I.N` is only ever a sum of such terms and concrete numbers
  (`I.nadd`, `I.nofNat`, `I.nsucc`, `I.nzero`). No operation takes a
  count together with a truth value, so a product of two truth values
  costs a gate.
{KNOWLEDGE}

Limits on the general layer (D, its soundness proof and what they
depend on):
- It is all you submit, and it may not reference the protected weights.
- The description size of D and the definitions it uses (every node
  counted, a numeral 1 per bit, a string 8 per byte) is at most the
  network's size budget: 8192 + 4E, or half the bits of its weights
  (each weight's sign and significant bits) where that is more, at
  most 16,384; and never above 24,576, however large the network.
  A copy of the weights measures more.
- lean_check with `checker` (D's name) shows, before you submit, whether
  D stays in the counted language and its description size against
  the budget, with its largest definitions.
- It must replay in the kernel within 120 s.
- Its count must not go with the last bits of the weights. With the
  run on the network the service runs D, with the same certificate and
  plan, on copies of the network in which every
  weight is moved by about 2^-20 or 2^-16 of itself. On each copy D
  must certify at least 9/10 of what it certifies on the network. A
  checker that computes on the weights it is given does; one that
  compares the weights with numbers of this network held in its code
  certifies nothing there. So leave room in what you compare: a
  threshold or a certificate number a little inside what the weights
  give, not exactly on it. A copy moves a sum of products of weights
  by up to about 2^-16 of the sizes of its terms; several times that
  is room enough.
- D is run as compiled code, so it must be its own compiled code:
  nothing `noncomputable` in D or what it uses, and no
  `implemented_by`, `extern`, `export`, `csimp` or `initialize` in
  your modules. A checker that cannot be run has no count.
A proof refused scoring stays verified, with its count.

The run, and what is left to the kernel:
- lean_check with `checker` (D's name), and with the certificate and
  the plan you mean to submit, makes the run before you submit. `run`
  in its answer is the count, the bill and the length a submission of
  that checker gets, and `last_bits` what it certifies on the copies.
  It costs a compile and seconds: use it whenever the checker changes.
- The run on the network and the eight runs on copies get an hour
  together, and each must run from start to end: Lean stops compiled
  code that recurses a few million calls deep (a million runs). A
  lean_check preview gives the nine runs two minutes; when they do not
  fit, it shows the run on the network alone, if that one was made.
- The kernel checks your soundness proof and nothing about the run.
  Keep it so: prove your lemmas for every list of inputs or indices and
  only then apply them to D's own list. A proof step about the concrete
  run (a `simp` or `split` on it, a `decide`) makes the kernel evaluate
  the run while checking the proof, which is slow and can exhaust
  memory, and which this run has no need of.
- Where the soundness proof does have the kernel compute (a decided
  fact about the graph, say): for the kernel an Array is a list.
  Building one entry by entry (`Array.ofFn`, `Array.range`,
  `Array.map`, `push`) walks the list for every entry: 512 entries cost
  seconds and a gigabyte. Write the data of a tensor of your own as
  `((List.range n).map f).toArray`. To have the kernel evaluate the
  specification's `semOps` or `semGraph`, rewrite with `semOps_eqK` or
  `semGraph_eqK` first (CompactCheck/SemanticsKernel.lean): the same
  tensors, built from lists and read through a tree.
{MODEL_NOTES}

A worked example, a scored brute-force proof (the baseline you should
beat): its checker and its soundness theorem are all of it.
{EXAMPLE}
{SECOND_EXAMPLE}

THE RESEARCH FOLDER
Research/ belongs to the run: every later session, of either phase,
reads and writes the same folder. Write text files with research_write,
list them with research_list, read them with read_file, and give
run_python files to read (`files`) and to write (`outputs`). Keep:
- Research/notes.md: your running account;
- Research/candidates/<id>.json, one per serious candidate (ids such as
  c001), a JSON object with at least these keys (null or [] where there
  is nothing yet): id, title, mechanism_claim, proof_sketch,
  predictions, experiment_refs, counterexamples, estimated_coverage,
  estimated_cost, cost_estimation_method, unresolved_questions,
  agent_assessment. agent_assessment is your opinion (draft, promising,
  weak, rejected, ...): it never says that a claim is proved; only a
  receipt of the acceptance service does;
- Research/experiments/ and Research/results/: code and what it found.
Every run_python call is kept as a record of its code, the inputs it
was given, the outputs it wrote and whether it completed. {RESEARCH_LIMITS}
Nothing in the folder is checked or counted.

YOUR TOOLS
{RESEARCH_TOOLS}
Budgets for this session: {BUDGETS}.

HOW TO WORK
- Start from the shortlist below: read the candidates' records and the
  experiments they cite, and find what the argument still assumes.
- Write the checker in Lean (the worked example is a place to start
  from) and have lean_check run it (`checker`) before you prove
  anything about it: what it certifies, its bill and its length. That
  is the run a submission gets, so the numbers are the real ones once
  the soundness proof is accepted.
- Prove the central lemma of a soundness proof early, in a module of
  its own, and submit it as a lemma (kind auxiliary): an accepted lemma
  is carried into your later rounds.
- Read the sizes with `I.weightShape` where you can, rather than writing
  this network's numbers into the checker, and prove it sound for every
  weight.
- Use Python for diagnosis, counterexample searches and certificates.
  When a candidate fails, record why in its record and in
  Research/notes.md, and revise it or take the next one.
- Name the candidate a proof comes from (candidate_id) when you submit.
- Use lean_check to develop; send `edits` to change part of a saved
  module. Submit when a module compiles without sorry.
- Watch the clock: every tool's answer says how many seconds are left.
- Modules accepted in earlier rounds are in your workspace (below).
  Import them rather than writing them again. Your unfinished modules
  are there too, listed apart: they are drafts, not accepted, until a
  submission of them is.

HOW TO ANSWER
Work with the tools, submit your candidates, then end with these sections
in this order, each starting on its own line. Write them before your
time runs out: a session that runs out of time leaves no notes.

CLAIM: one sentence: what you proved and submitted this round, as the
receipts say.
WHY IT HELPS: the mechanism your proof rests on, which step of the
checker relies on it, and what would have to be different about another
network's weights for the checker to certify less there.
NOTES: what to try next, what failed and why, the provisional counts and
bills you measured, and which unfinished modules to go on with.

PART 2: REBUILT EACH ROUND

THIS ROUND
{PHASE_NOW}

THE SHORTLIST FROM DISCOVERY
{SHORTLIST}

SCOREBOARD
{SCOREBOARD}

YOUR SUBMISSIONS SO FAR
{RECEIPTS}

YOUR RESEARCH (your own records: estimates are provisional)
{RESEARCH}

YOUR WORKSPACE
{WORKSPACE}

LATEST NOTES
{NOTES}

{AIM}
````

#### The discovery round

The template of round 1, `open_lane_discovery_v2.md`, is the same except:

- THIS PHASE says what discovery is for: Python experiments and arguments, saved as candidates, with a small Lean
  allowance.
- There is no paragraph on the plan, and no bullet on lean_check's description size.
- After the budgets come the Lean allowance (`{PROBE_ALLOWANCE}`) and what a Lean check in this phase must name.
- HOW TO WORK and HOW TO ANSWER ask for candidates and provisional estimates; no submission is expected.
- Part 2 has THE VERIFIED BASELINE (`{SCOREBOARD}`) and THE DISCOVERY PHASE'S LEAN CHECKS (`{PROBES}`), and no
  shortlist and no aim.

<details>
<summary>The whole of <code>open_lane_discovery_v2.md</code></summary>

````text
PART 1: SENT EVERY ROUND

You are proving, in Lean 4 with Mathlib, how accurate a small trained
network is, with a proof that is as cheap as possible to check.

GOAL
We want a machine-checked lower bound on the network's accuracy: a
theorem that it answers at least N of its inputs correctly, and a proof
whose checking is as short as possible. Brute force, checking every
input, is the longest proof. The better you understand how the network
computes, the more checking your proof can skip. Anything you can prove
is allowed: there is no fixed list of argument shapes.

THE PLAN OF THIS RUN
{PHASE_SCHEDULE}

{AFTER_ROUNDS}

THIS PHASE: DISCOVERY
Your current task is to develop promising explanations and verification
methods using Python experiments and mathematical reasoning. Record each
serious candidate's mechanism, argument, evidence, failure cases, and
estimated benefit. Challenge its assumptions through counterexample
searches or other discriminating tests appropriate to the claim. Full
Lean formalization belongs to the later phase. Use the small Lean
allowance only when resolving a specific uncertainty would materially
help discovery. All Python coverage and cost estimates remain
provisional.

THE NETWORK
An instance of this PyTorch module (its full source):
{MODEL_SOURCE}
Task: {TASK_DESCRIPTION}
Sizes: {SIZE_SETTINGS}.
The network of this session, with the number of inputs it answers
correctly (what a complete proof certifies), E (the cost of reading the
weights) and B (the cost of brute force):
{NETWORKS}

SCORING
{METRIC}
Only a scored proof has a length (next sections). Verified proofs and
lemmas are recorded and do not move the score.

WHAT A PROOF IS
The Lean project CompactCheck defines the network's computation over the
rationals and the reals and what "correct" means (Spec.lean). For every
network the service generates a protected module with the network:
{PROTECTED_INTERFACE}
Your modules import it (and CompactCheck, Mathlib) for `graph` and
`task`, and never mention the weights: what you prove holds for every
weight.

A result has two parts, and you write the first.
1. Soundness, which is mathematics. You write a checker `D` (next
   section) and prove that, whatever the weights, it never counts more
   inputs than the network answers correctly. The service compiles your
   modules in a box, replays every constant through the kernel, and
   accepts the soundness theorem only with the standard axioms (propext,
   Classical.choice, Quot.sound): no sorry, no native_decide.
2. The run, which is arithmetic. The service runs your compiled checker
   on the network's weights, with your certificate and plan, and takes
   the count and the bill from that run. You prove nothing about the
   run and claim no count: in this run there is no instance theorem and
   no theorem of `Target`.
By your soundness theorem the count the run returns is a proved lower
bound on the number of inputs the network answers correctly. A proof
whose soundness theorem the kernel accepts and whose checker runs is
VERIFIED: its count is recorded.

The specification, from Spec.lean:
{SPEC}

WHAT A PROOF COSTS: THE COUNTED LANGUAGE
A verified proof gets a LENGTH only if it is SCORED. For that you write
a checker `D : Checker`: a function of an interpreter `I : Interp` whose
operations are the only way to touch a number of the network. The
service runs D with its own counting interpreter, which charges every
operation. You prove D sound for all weights. Your submission names D,
the soundness theorem and the certificate:

    theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task

The service builds this statement itself, so yours must match exactly.
The run it then makes is `CostM.billed (D Interp.counting) ⟨weights,
cert⟩` on the network's weights and your certificate. If that is
`some (N, L)`, N is the count and L the bill. If it is `none` (the
checker fails), there is no count and the submission is rejected.

Length = L (the bill) + E (the weights, charged once) + the number of
certificate numbers (charged 1 each).

The interface a checker is written against, the counting interpreter
with its prices, and the specification lemmas for proofs
(CountedOps.lean):
{COUNTED_OPS}
The counting interpreter's monad and primitives (Counted.lean):
{COUNTED}
{EXTRA_SOURCES}

What a checker may use. The service checks this mechanically and lists
what it refused:
- D's own code may use the interpreter's fields, Lean's structural
  functions on Nat, Bool, List, Array, Option, Prod, Fin and String, your
  own definitions built from these, and the protected graph and task.
- Never Interp.counting, CostM or Q (the counting interpreter is the
  service's to run), the protected weights, the certificate as data, or
  Classical.
- `I.weightShape` and `I.weightSize` (a tensor's shape and data length)
  are free structural reads. A tensor is well formed when its size is
  the product of its shape, and a checker may branch on that concrete
  comparison. Weight shapes and the certificate's size are concrete and
  may be branched on: this is how one checker reads the sizes of the
  network it is run on.
- There is no branching on a truth value `I.B`. It can only become a
  count (`I.countB`: 1 if true; `I.nscale k`: a concrete k if true),
  choose between two numbers (`I.selectV`, charged) or pass through a
  charged gate (`I.band`, `I.bor`, `I.bnot`).
- A count `I.N` is only ever a sum of such terms and concrete numbers
  (`I.nadd`, `I.nofNat`, `I.nsucc`, `I.nzero`). No operation takes a
  count together with a truth value, so a product of two truth values
  costs a gate.
{KNOWLEDGE}

Limits on the general layer (D, its soundness proof and what they
depend on):
- It is all you submit, and it may not reference the protected weights.
- The description size of D and the definitions it uses (every node
  counted, a numeral 1 per bit, a string 8 per byte) is at most the
  network's size budget: 8192 + 4E, or half the bits of its weights
  (each weight's sign and significant bits) where that is more, at
  most 16,384; and never above 24,576, however large the network.
  A copy of the weights measures more.
- It must replay in the kernel within 120 s.
- Its count must not go with the last bits of the weights. With the
  run on the network the service runs D, with the same certificate and
  plan, on copies of the network in which every
  weight is moved by about 2^-20 or 2^-16 of itself. On each copy D
  must certify at least 9/10 of what it certifies on the network. A
  checker that computes on the weights it is given does; one that
  compares the weights with numbers of this network held in its code
  certifies nothing there. So leave room in what you compare: a
  threshold or a certificate number a little inside what the weights
  give, not exactly on it. A copy moves a sum of products of weights
  by up to about 2^-16 of the sizes of its terms; several times that
  is room enough.
- D is run as compiled code, so it must be its own compiled code:
  nothing `noncomputable` in D or what it uses, and no
  `implemented_by`, `extern`, `export`, `csimp` or `initialize` in
  your modules. A checker that cannot be run has no count.
A proof refused scoring stays verified, with its count.

The run, and what is left to the kernel:
- lean_check with `checker` (D's name), and with the certificate and
  the plan you mean to submit, makes the run before you submit. `run`
  in its answer is the count, the bill and the length a submission of
  that checker gets, and `last_bits` what it certifies on the copies.
  It costs a compile and seconds: use it whenever the checker changes.
- The run on the network and the eight runs on copies get an hour
  together, and each must run from start to end: Lean stops compiled
  code that recurses a few million calls deep (a million runs). A
  lean_check preview gives the nine runs two minutes; when they do not
  fit, it shows the run on the network alone, if that one was made.
- The kernel checks your soundness proof and nothing about the run.
  Keep it so: prove your lemmas for every list of inputs or indices and
  only then apply them to D's own list. A proof step about the concrete
  run (a `simp` or `split` on it, a `decide`) makes the kernel evaluate
  the run while checking the proof, which is slow and can exhaust
  memory, and which this run has no need of.
- Where the soundness proof does have the kernel compute (a decided
  fact about the graph, say): for the kernel an Array is a list.
  Building one entry by entry (`Array.ofFn`, `Array.range`,
  `Array.map`, `push`) walks the list for every entry: 512 entries cost
  seconds and a gigabyte. Write the data of a tensor of your own as
  `((List.range n).map f).toArray`. To have the kernel evaluate the
  specification's `semOps` or `semGraph`, rewrite with `semOps_eqK` or
  `semGraph_eqK` first (CompactCheck/SemanticsKernel.lean): the same
  tensors, built from lists and read through a tree.
{MODEL_NOTES}

A worked example, a scored brute-force proof (the baseline you should
beat): its checker and its soundness theorem are all of it.
{EXAMPLE}
{SECOND_EXAMPLE}

THE RESEARCH FOLDER
Research/ belongs to the run: every later session, of either phase,
reads and writes the same folder. Write text files with research_write,
list them with research_list, read them with read_file, and give
run_python files to read (`files`) and to write (`outputs`). Keep:
- Research/notes.md: your running account;
- Research/candidates/<id>.json, one per serious candidate (ids such as
  c001), a JSON object with at least these keys (null or [] where there
  is nothing yet): id, title, mechanism_claim, proof_sketch,
  predictions, experiment_refs, counterexamples, estimated_coverage,
  estimated_cost, cost_estimation_method, unresolved_questions,
  agent_assessment. agent_assessment is your opinion (draft, promising,
  weak, rejected, ...): it never says that a claim is proved; only a
  receipt of the acceptance service does;
- Research/experiments/ and Research/results/: code and what it found.
Every run_python call is kept as a record of its code, the inputs it
was given, the outputs it wrote and whether it completed. {RESEARCH_LIMITS}
Nothing in the folder is checked or counted.

YOUR TOOLS
{RESEARCH_TOOLS}
Budgets for this session: {BUDGETS}.
The discovery phase's Lean allowance, a total over all its rounds and
sessions (not per round): {PROBE_ALLOWANCE}. A lean_check or an
auxiliary submit_candidate in this phase names `candidate_id` and
`question`, the specific uncertainty it settles (a lemma connecting the
argument to the definitions, whether an operation exists, whether a
central statement can be written, whether a fragment of a checker
compiles). A compile is not an acceptance; an accepted lemma is
accepted as exactly the statement its receipt shows, and goes on to
your later rounds. Checkers are submitted for a count in the
formalization phase. A trivial or unrelated lemma says nothing about a
candidate.

HOW TO WORK
- Study the weights with run_python (floats, numpy) and find what the
  network computes. State candidate mechanisms and the arguments that
  would turn them into a proof, with their assumptions.
- Test each candidate's sufficient conditions on every input you can,
  search for counterexamples, and estimate what a checker built on it
  would certify and what it would cost under the counted language. Keep
  each estimate with how you made it: they stay provisional.
- Revise or reject candidates as the evidence says, and record why.
- Save candidate records, experiments and results in Research/ as you
  go: a session can end before its answer, and the folder keeps what you
  wrote.
- Watch the clock: every tool's answer says how many seconds are left.
  The time kept after that is for your answer.
- No submission is expected in this phase; a round without one is the
  plan, not a failure.

HOW TO ANSWER
End with these sections in this order, each starting on its own line.
Write them before your time runs out.

CLAIM: one sentence: the strongest candidate so far and its state.
WHY IT HELPS: the mechanism and the argument, the evidence for and
against, and the estimates (provisional).
NOTES: what to test next, what failed and why, which candidates and
files in Research/ matter, and unfinished Lean modules.

PART 2: REBUILT EACH ROUND

THIS ROUND
{PHASE_NOW}

THE VERIFIED BASELINE (accepted by the service; not an estimate)
{SCOREBOARD}

YOUR SUBMISSIONS SO FAR
{RECEIPTS}

YOUR RESEARCH SO FAR (your own records: estimates are provisional)
{RESEARCH}

THE DISCOVERY PHASE'S LEAN CHECKS
{PROBES}

YOUR WORKSPACE
{WORKSPACE}

LATEST NOTES
{NOTES}
````

</details>

#### Slots filled the same way in every run

Part 1:

- `{PHASE_SCHEDULE}`:

  > This run has two phases on a fixed schedule. Rounds 1 to 1 are discovery: Python experiments and mathematical
  > arguments, written to the research folder, with a small Lean allowance. Rounds 2 to 5 are formalization: the
  > strongest saved candidates are turned into accepted Lean results. Neither phase ends early for want of a
  > submission.

- `{AFTER_ROUNDS}`:

  ```text
  This run is about one network. One thing comes after its rounds, and
  it says what a good proof is:
  - Then the checker of your best scored proof is read: does its count come
    from what it computes on the weights it is given, or from numbers of
    this network written into its code? A checker's own code is not
    charged, so its length means something only in the first case.
  ```

- `{METRIC}`, with E and B of the run's network in its last line:

  ```text
  Your score is the cost of finishing. For a checked proof P, the completion cost is

      F(P) = length(P) + c * (correct - certified(P))

  with correct the number of inputs the network answers correctly, certified(P) the number P certifies, and c
  what brute force charges for one input (the single rule's charge, read from round 0's brute-force proof; B
  divided by the number of inputs when there is none). F(P) is what P would cost with the rest certified by
  brute force: a computed figure, not a proof that was built and checked. The score is B divided by the smallest
  F over the checked proofs, brute force among them, so it is never below 1. A submission improves the score
  when it lowers the best completion cost found so far: a complete proof by being shorter, a partial proof by
  certifying its inputs for less than brute force would. There are no budgets to aim at.
  E (reading the weights) and B (brute force) per size setting: v64: E 1,088, B 11,257,513,024.
  ```

- `{PROTECTED_INTERFACE}`:

  ```lean
  namespace Protected.N_<network>     -- for example Protected.N_max2_v64_s0
  def graph : Graph := ...            -- the network's graph, operation by operation
  def weights : Weights ℚ := ...      -- every weight, an exact dyadic rational
  def task : Task := ...              -- the task: input space and label function
  end Protected.N_<network>
  ```

- `{SPEC}`: the Lean service's [`CompactCheck/Spec.lean`](https://github.com/WFJKK/Compact-Proof-Checker/blob/eab37d3/CompactCheck/Spec.lean), whole.
- `{COUNTED_OPS}`: the part of the Lean service's
  [`CompactCheck/CountedOps.lean`](https://github.com/WFJKK/Compact-Proof-Checker/blob/eab37d3/CompactCheck/CountedOps.lean) that the run offers
  ([`core/open_lane/surface/minimal/CompactCheck/CountedOps.lean`](core/open_lane/surface/minimal/CompactCheck/CountedOps.lean)): the counted language without the rules for groups of inputs.
- `{COUNTED}`: the Lean service's [`CompactCheck/Counted.lean`](https://github.com/WFJKK/Compact-Proof-Checker/blob/eab37d3/CompactCheck/Counted.lean), whole.
- `{KNOWLEDGE}`:

  > The interface above is the part of Interp that this run offers. The structure has further fields, kept for
  > other experiments: a proof whose checker reaches one of them is not counted in this run (the section on your
  > tools says what the run offers and how you are told). Nor is one that takes an Interp or a Task apart (a
  > pattern match or `cases` on one binds every field): use their projections, as `I.single` and `task.label`.

- `{SECOND_EXAMPLE}`: nothing.
- `{RESEARCH_LIMITS}`: "The folder holds up to 50 MB in 500 files."
- `{RESEARCH_TOOLS}`: the seven tools, and the files of the Lean project that read_file and search_library reach.
  Since 4 December 2026 a run may also let these two tools search and read all of Mathlib's source
  (`open_lane.libraries: [mathlib]`, [docs/decisions/libraries.md](docs/decisions/libraries.md)); the three
  reported runs could import Mathlib and not look into it. The text below is theirs.
  In the attention and the recurrent run the worked example's path is its own.

  <details>
  <summary>The text in the linear run</summary>

  ```text
  - lean_check: Save a Lean module in your workspace and compile it against the protected module of a network,
    which the service builds (Protected.N_<network>: its graph, weights and task; the answer names it,
    `protected_module`). Give the module's full `source`, or `edits` to the module saved at `path`: each
    replaces its `old` text, which must occur exactly once, by its `new` text, in order (no edits: compile the
    module as saved). Returns the compiler's messages (errors, goals, #eval output). With `checker`, the name of
    your checker D, a successful compile also returns what a submission of that checker would get, measured as
    the service measures it (`scoring_preview`): whether D uses only the counted language (the constants it is
    refused for, if not), its description size against the budget, with its largest definitions, the run (`run`:
    the count the compiled D certifies on the network with this call's `certificate` and `plan`, its bill, and
    the length they make) and the last-bits test (the count on copies whose weights differ in their last bits).
    Each call counts against the compile budget. A call is stopped after a compile's limit (the session's prompt
    says it) unless it asks for more with `max_seconds` (at most 3,600), and never runs past the session's time;
    the answer gives the limit that applied (`limit_s`). In the discovery phase a call must name candidate_id
    and question, and counts against the discovery phase's Lean allowance (a total over the phase); a compile is
    never an acceptance.
  - run_python: Run Python code in the recipe sandbox with `weights` (a dict of numpy arrays, the network's
    state_dict), `info` (sizes and input_space) and `np` in scope; returns what it printed. No network access;
    the recipe time and memory limits apply. Each call starts in a fresh folder, but for py/, your Python
    workspace: what your code leaves in py/ (code, results such as arrays or JSON) is there for your later calls
    and your next session, and `import name` loads py/name.py. `save_as` (py/<name>.py) keeps the code itself
    there as a module before it runs. The answer says what was saved, removed or not kept. `files` (paths
    Research/...) are put in the folder, read-only, at the same paths, and a folder of a .py among them is
    importable; `outputs` (paths Research/...) are what your code writes at out/Research/..., kept in the
    research folder when the code completes. Every call is kept as an experiment record (its code, inputs,
    outputs and status); `python.ok` says whether your code raised.
  - search_library: Search the files of the Lean project that this run offers (your prompt lists them) with a
    regular expression, matched against each line's text (not against file names or line numbers); returns the
    matching lines as file:line: text. To read a stretch of a file, use read_file.
  - read_file: Read lines of a module of your workspace (Candidate/<Name>.lean: those you saved with lean_check
    and those carried over from earlier rounds), of a draft set apart (drafts/Candidate/<Name>.lean), of a text
    file of your Python workspace (py/...), of a text file of the research folder (Research/...) or of one of
    the files of the Lean project that this run offers (your prompt lists them; no other file can be read).
    Returns up to 400 numbered lines from `start`.
  - submit_candidate: Submit modules from your workspace to the acceptance service: your checker with its
    soundness proof (`scored`), or a lemma (kind auxiliary, with `theorem`). For a checker, the service has the
    kernel check the soundness theorem and then runs the compiled checker on the network itself, with the
    certificate and the plan you give: you claim no count and prove nothing about the run. Returns the receipt:
    status accepted or rejected with the reason, the axioms, the count the run certified (`certified_count`) and
    the scoring block (status scored or refused, the bill and the length). Each call counts against the
    submission budget. In the discovery phase only lemmas (kind auxiliary) are taken, naming candidate_id and
    question, within the discovery phase's Lean allowance. In the formalization phase candidate_id may name the
    research candidate a proof comes from.
  - research_write: Write a text file of the run's research folder (Research/...), kept for every later session
    of the run: notes, candidate records (Research/candidates/<id>.json), the shortlist
    (Research/shortlist.json), experiment code. Nothing in it is checked or counted.
  - research_list: List the files of the run's research folder under a prefix (default Research/), with their
    sizes and the round that last wrote each.
  The tools answer one call at a time, in the order you make them: a call starts when the one before it has
  answered. Your Python workspace (py/) holds up to 50 MB in 200 files.
  Of the Lean project, read_file and search_library reach these files and no others:
    CompactCheck/Check.lean (an excerpt)
    CompactCheck/Counted.lean
    CompactCheck/CountedCheck.lean (an excerpt)
    CompactCheck/CountedGeneral.lean (an excerpt)
    CompactCheck/CountedGeneralSound.lean (an excerpt)
    CompactCheck/CountedOps.lean (an excerpt)
    CompactCheck/Eval.lean
    CompactCheck/Exp.lean (an excerpt)
    CompactCheck/ExpSound.lean (an excerpt)
    CompactCheck/LinAlg.lean (an excerpt)
    CompactCheck/Network.lean
    CompactCheck/Semantics.lean
    CompactCheck/SemanticsKernel.lean
    CompactCheck/Soundness.lean (an excerpt)
    CompactCheck/Spec.lean
    CompactCheck/Task.lean (an excerpt)
    CompactCheck/Tensor.lean
    CompactCheck/Walk.lean (an excerpt)
    accept/allowlist.txt (an excerpt)
    examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean
    lean-toolchain
  An excerpt holds the lines of a file that this run offers, with line numbers of its own. Docs and other files
  that these files mention are not part of this run.
  The compiled library CompactCheck holds more than these files show, since it serves other experiments as well.
  What it holds beyond them is not part of this run. Do not go looking for it (#print or #check of names you
  were not shown, or listing its constants), and if a search tactic such as exact? offers you one of its
  constants that is not shown here, leave it. A proof in which a definition, a statement or a proof of yours
  mentions such a constant is not counted: lean_check and submit_candidate say so in their answer (`offered`),
  with the constants. Lean's own library and Mathlib are yours to use.
  ```

  </details>

- `{BUDGETS}`, with 5,400 s of wall clock in the attention and the recurrent run:

  > 60 lean_check calls, 40 run_python calls, 4 submissions, 3,600 s of wall clock, of which the last 600 s are
  > kept for your answer. Every tool's answer says how many seconds are left before them (`remaining.seconds`); no
  > call runs past that (a compile, a program or a submission still running is stopped), and when none are left
  > the tools refuse. One lean_check is stopped after 600 s unless the call asks for more with max_seconds (at
  > most 3,600)

- `{PROBE_ALLOWANCE}` (discovery):

  > 3 lean_check compiles, 1 auxiliary submissions and 600 s of their wall clock (the service's work and Lean's
  > questions included)

Part 2, rebuilt each round:

- `{PHASE_NOW}`: the round and its phase, as
  "Round 2: formalization round 1 of 4, the last proof round being 5." In the last discovery round it also asks for
  `Research/shortlist.json`, the candidates to formalise in order of priority.
- `{SHORTLIST}` (formalization): the candidates in the order discovery ranked them, each with its reason, the
  agent's assessment, its estimates and its mechanism.
- `{SCOREBOARD}`: the score and the cheapest way to finish the network. In round 5 of the attention run:

  ```text
  Score: 31904.570 (cost of finishing; brute force is 1.000)
    attn-max4-v64-s0: 31904.570. Cheapest complete proof: length 6,919,742, certifying all 16,775,920 correct
    inputs (B = 220,771,393,664).
  ```

- `{RECEIPTS}`: every earlier submission and what its receipt says, one line each, as

  ```text
  - round 4 submission 2: attn-max4-v64-s0: ok, certified 16775920, length 6,919,742 (bill 6,911,422); finishing
    from it costs 6,919,742, against 220,771,393,664 for brute force (a ratio of 31904.570)
  ```

- `{RESEARCH}`: the candidate records in the research folder (title, the agent's assessment, estimates) and its
  files.
- `{PROBES}` (discovery): what is left of the Lean allowance, and the checks made with it.
- `{WORKSPACE}`: the modules accepted in earlier rounds, compiled into the workspace before the session; the last
  session's unfinished modules; the files of the Python workspace.
- `{NOTES}`: the NOTES of the latest round's answer, at most 6,000 characters.
- `{AIM}` (formalization), with the score of the round:

  > Raise the score. It stands at: cost_of_finishing: 31904.570. Before writing, weigh several approaches (a
  > better account of how the network computes, a cheaper checker for the same inputs, covering inputs still
  > uncertified) and pursue the one you expect to raise it most.

In round 1 the research folder, the receipts, the workspace and the notes are empty.

#### Slots each run fills in

| Slot | Linear max of 4 | Attention max of 4 | Second-largest of 3 |
| --- | --- | --- | --- |
| `{MODEL_SOURCE}` | [`models/max4/model.py`](models/max4/model.py) | [`models/attn-max4/model.py`](models/attn-max4/model.py) | [`models/rnn-2nd-argmax3-real/model.py`](models/rnn-2nd-argmax3-real/model.py) |
| `{TASK_DESCRIPTION}` | Each input is a sequence of n_ctx tokens in {0, ..., d_vocab - 1}, given as one-hot vectors; the output is one of the d_vocab tokens. Which output is correct is defined by the label function of the protected module's task (`task.label`). | Each input is a sequence of n_ctx tokens in {0, ..., d_vocab - 1}, given as one-hot vectors; the output is one of the d_vocab tokens. The network's output is read at the last position. Which output is correct is defined by the label function of the protected module's task (`task.label`). | Each input is a sequence of n_ctx real numbers, each drawn independently from the standard normal distribution, given as a tensor of shape (batch, n_ctx, 1); the correct output is the position (0 to n_ctx - 1) of the second-largest number. (This run's prompt still named the task; since 3 December 2026 the sentence ends as in the other two columns.) |
| `{SIZE_SETTINGS}` | v64: n_ctx=4, d_vocab=64, d_model=8 (16,777,216 inputs) | v64: n_ctx=4, d_vocab=64, d_model=32, d_head=32 (16,777,216 inputs) | k1024: n_ctx=3, n_bins=1024, d_hidden=4 (1,073,741,824 cells) |
| `{NETWORKS}` | max4-v64-s0 (v64): correct 16,743,886 of 16,777,216 (99.801%); E 1,088; B 11,257,513,024 | attn-max4-v64-s0 (v64): correct 16,775,920 of 16,777,216 (99.992%); E 8,320; B 220,771,393,664 | rnn-2nd-argmax3-real-k1024-s0 (k1024): right with probability about 98.451% (16,777,216 real inputs drawn from the normal), 1,057,111,616 of its 1,073,741,824 cells; E 2,078; B 165,356,242,974 |
| `{EXAMPLE}` | brute force on a max-of-2 network of the same kind, [`Max2TinyRun.lean`](https://github.com/WFJKK/Compact-Proof-Checker/blob/eab37d3/examples/open_lane/max2_tiny_run/Candidate/Max2TinyRun.lean) | brute force on a max-of-2 network of the same architecture, [`AttnTinyRun.lean`](https://github.com/WFJKK/Compact-Proof-Checker/blob/eab37d3/examples/open_lane/attn_max2_tiny_run/Candidate/AttnTinyRun.lean) | the rule for one cell on every cell of a smaller network of the same architecture, `RnnRealTinyRun.lean` (`examples/open_lane/rnn_real_tiny_run/` in the Lean service) |
| `{EXTRA_SOURCES}` | nothing | the parts of [`CountedGeneral.lean`](core/open_lane/surface/minimal/CompactCheck/CountedGeneral.lean), [`CountedGeneralSound.lean`](core/open_lane/surface/minimal/CompactCheck/CountedGeneralSound.lean) and [`ExpSound.lean`](core/open_lane/surface/minimal/CompactCheck/ExpSound.lean) that the run offers: one input's forward pass on a general network as a counted operation, that it is sound, and the bounds on the exponential | nothing |
| `{MODEL_NOTES}` | below | below | below |

Since 3 December 2026 two things are different in every new run. `{EXTRA_SOURCES}` begins with the two files on
ranges, `RangeOps.lean` and `Ranges.lean`, under a note that they are rules of arithmetic and say nothing about a
network. And a run on real inputs has as its example `RnnRealTinyStart.lean` (every cell of a smaller network,
with a test of one cell that accepts none), with notes that do not speak of a rule for one cell
([`models/rnn-2nd-argmax3-real/config.yaml`](models/rnn-2nd-argmax3-real/config.yaml)). The table and the notes
here are those of the three runs reported above.

`{MODEL_NOTES}` of the linear run:

```text
- The worked example below is brute force on a smaller network of this
  kind (two positions, vocabulary size 8, hidden width 4, 64 inputs),
  not this session's network. Its checker and its soundness proof hold
  for any size.
- Time: at vocabulary size 64 the service ran a checker of 64 forward
  passes (a bill of 42,944), compiled, on the network and on its eight
  copies in 2 s, and the whole submission took 7 s. At vocabulary size
  16 it ran brute force (65,536 forward passes, a bill of 7,274,496) on
  the network and on its eight copies, and the whole submission took
  103 s. A development compile gives the nine runs 120 s.
- At vocabulary size 64 `allInputs task.space` is a list of 16,777,216
  inputs. A compiled checker that mentions it builds the whole list
  before it does anything else: the same 64 forward passes, taken as
  the first 64 entries of that list, took 32 s.
```

Of the attention run:

```text
- The worked example below is brute force on a smaller network of this
  architecture (two positions, vocabulary size 8, width 4, 64 inputs) on
  another task, not this session's network. Its checker and its soundness
  proof hold for any size.
- Time: at vocabulary size 64 and width 32 the service ran a checker of
  64 forward passes (a bill of 842,176), compiled, on the network and
  on its eight copies in 8 s, and the whole submission took 14 s. A
  development compile gives the nine runs 120 s. The first compile
  against the network in a session also builds the network's module:
  about two minutes.
- At vocabulary size 64 `allInputs task.space` is a list of 16,777,216
  inputs. A compiled checker that mentions it builds the whole list
  before it does anything else: 32 s for the nine runs of 64 forward
  passes taken from it, on a network with as many inputs.
```

Of the recurrent run:

```text
- The worked example below runs the rule for one cell on every cell of a much smaller network of this
  architecture (three positions, 8 bins, 4 units, 512 cells), not this session's network. Its checker and
  its soundness proof hold for any size.
- At 1,024 bins `allInputs task.space` is a list of 1,073,741,824 cells: far too many to build. A checker
  that runs the rule for one cell on every cell does not finish.
- The probability that this network answers correctly is not known exactly: it was estimated from
  16,777,216 real inputs drawn from the standard normal distribution. Scores that use it are estimates.
  No count of cells reaches it: a cell whose inputs do not all have one label is never right everywhere.
- The rule for one cell answers false, at no charge, for a cell with an end bin (bin 0 or the last, which
  are unbounded) and for a cell whose inputs do not all have one label.
- Elaborating a proof that leaves Lean to unfold `task.space` (as unifying a checker with its definition
  can) reaches Lean's recursion limit at 1,024 bins, where `List.range 1024` is unfolded: rewrite with the
  definitions (`rw [CostM.exec, D] at h`) instead.
```

#### The reading

After part 1 of `open_lane_v7.md` (part 1 of the formalization template without THE PLAN OF THIS RUN, THIS PHASE
and THE RESEARCH FOLDER, with the five tools and its own HOW TO WORK and HOW TO ANSWER), the reading's session gets
this text. Its slots name the locked proof and its result (`{FROM_NETWORK}`, `{FROM_RESULT}`, `{CHECKER}`,
`{LOCKED}`), the two checks of the service with this checker's numbers (`{GUARDS}`: the size of its code, the
last-bits test), and nothing for `{SEED_CHECK_RESULT}` and `{FREE}` in these runs.

<details>
<summary>The whole of <code>open_lane_code_review.md</code></summary>

````text
THIS SESSION: READ THE CHECKER
The proof rounds of this run are over. The best of your scored proofs
that could be locked was of {FROM_NETWORK}: {FROM_RESULT}
{SEED_CHECK_RESULT}

This session proves nothing and scores nothing, and nothing in it can
undo what was accepted. What the first part of this message says about
raising a score is background here. Read that proof's checker as someone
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
````

</details>
