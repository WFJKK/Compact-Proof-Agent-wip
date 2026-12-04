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
