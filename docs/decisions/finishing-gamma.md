# gamma: the weight of what a proof leaves uncertified (7 December 2026)

## What was decided

The cost of finishing gets a weight, `finishing_gamma`, in front of the charge for the correct inputs a proof
does not certify:

    F = L + γ × c × max(0, K − C)
    Score = B / best F

L is the proof's full length, C its certified count, K the reference count of correct inputs, c the cost of
brute force on one input and B the cost of brute force on all. γ = 1 is the score as it always was, and it is
the default: no earlier result changes.

Below 1, a short proof that certifies less gains on a long proof that certifies more. γ × c is the price of
one correct input left out.

## Where it is

- The setting: `finishing_gamma` at the top level of a run's settings (config/defaults.yaml), a number above 0.
- The score: core/scoring.py. A run's networks carry the run's gamma (`with_gamma`, called by
  `core.loop.select_networks`), and `charge_per_input` is gamma times c. Every place that computes a finishing
  cost uses it: `finishing_detail`, `network_metrics`, the stages' `finishing_total`, and the sums a free
  round's receipt comes with.
- The agent is told: a free run's prompt has γ in the formula and its value among the evaluator's numbers.
  Every other prompt on the cost of finishing states it too (below), so any workflow may run with it.
- The report names the gamma beside the cost of finishing when it is not 1.

## The attention network on four tokens (attn-max4-v64-s0)

Numbers of 27 November 2026: B = 220,771,393,664, c = 13,159, K = 16,775,920.

| Proof | Certified C | Length L | Left out K − C |
| --- | ---: | ---: | ---: |
| The agent's (Checker7.D) | 16,775,920 | 6,157,945 | 0 |
| The paper's cubic | 16,321,802 | 5,623,841 | 454,118 |
| The paper's sub-cubic, best of 100 | 13,181,814 | 1,139,185 | 3,594,106 |

The sub-cubic proof is 5,018,760 operations shorter than the agent's and leaves 3,594,106 correct inputs out.
It wins once an input left out costs less than 5,018,760 / 3,594,106 = 1.40 operations, where brute force on
one input costs 13,159:

| γ | Best of the three |
| --- | --- |
| above 1.06 × 10⁻⁴ | the agent's proof (score 35,851 at any γ) |
| 6.4 × 10⁻⁶ to 1.06 × 10⁻⁴ | the sub-cubic proof |
| below 6.4 × 10⁻⁶ | neither: a proof that certifies one input scores more |

The sub-cubic proof overtakes the cubic one at γ = 1.09 × 10⁻⁴. The cubic proof is never the best of the three.

## What a small gamma gives away

A proof that certifies a single input by one forward pass has F of about γ × c × K, so it scores about
1 / γ (times T / K). At γ = 10⁻⁴ that is about 10,000 on this network, for no understanding at all. So:

- scores of different gammas cannot be compared with each other;
- within one gamma, the score to beat is about 1 / γ, not 1.

## In every prompt (7 December 2026, later the same day)

At first only the free prompt stated γ, so a gamma other than 1 needed a free run. Now γ is a parameter of
every prompt that states the score:

- The score's text of the other workflows (`core/agent/build_prompt.py` `metric_text`, and on real inputs
  `core/open_lane/prompt.py` `metric_text_real`) writes `F(P) = length(P) + gamma * c * (correct - certified(P))`
  and gives the value, `gamma = 0.25` say, with what it weighs.
- The scoreboard names the price of what a proof leaves out as `gamma * c`, not as brute force's.
- The seed check's network carries the run's gamma and its result is priced with it; the locked proof's line
  in the stages' prompts names it.

At γ = 1 every one of these texts reads word for word as before, so a run at 1 is given exactly the prompt the
runs before it were given and stays comparable with them.

The rule is now: a gamma other than 1 needs `metric: cost_of_finishing`, the one score with a term for what a
proof leaves out. The prompts of the stages after the proof rounds (the scaling question, the code review) ask
how a proof's length grows and state no score, so they have no γ.

