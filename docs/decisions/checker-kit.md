# A run can offer the checker kit, and none does unless asked (11 December 2026)

## What happened

The user asked what the agents build every time, and to build that once. The final proofs of seven runs
(linear-max4, attn-max4 and the 3-number network, free and ptl runs: 1,478 theorems and 857 definitions)
were sorted by kind. Almost none of it is about the network:

- A program logic for the counted language, rebuilt in every run. Three runs defined the same two
  predicates under different names: every result satisfies `P` (`Sat`, `Spec`) and the bill grows by at
  most `k` (`Bd`, `Bill`, `BdE`). Each then proved rules for `pure`, `>>=` and `if`, one rule per
  operation, and rules for its own loops: 90 to 230 lemmas per run. The 3-number runs pushed run
  equations through by hand instead.
- The same small loops with value and bill proofs: sums and dot products, the least or greatest of a list,
  "all of these hold", reading a row of weights.
- The step from the checker's count to a count of inputs (`vol_le_cnt`, `cnt_split`, `count_eq`,
  `countP_flatMap_range`, ...).

None of the runs imported MechLib, which has nothing for this: it is about mathematics, not about the
counted language.

## The decision

1. The Lean service has a checker kit, `CompactCheck/Kit.lean` and `CompactCheck/Kit/` (its
   `docs/KIT.md`): `Sat` and `Bill` with their rules, `for` loops over lists, what every operation of the
   counting interpreter returns and charges, and the step from a sum of verdicts to a `countP`, with two
   worked examples. Theorems only, so what a checker may call, what it is charged and the trusted base do
   not change. Nothing about a network, a task or groups of inputs: it is the same for brute force and for
   any cleverer checker, and no file of it matches an expression the minimal surface forbids.
2. A run offers it only with `open_lane.kit: true`. Then the surface shows its files whole and the
   references for checkers say, in a line of their own:

   > CompactCheck/Kit.lean and CompactCheck/Kit/: what a soundness proof needs before it can say anything
   > about the network, proved once: what each counted operation returns and charges, rules for do blocks,
   > if and for loops, and the step from a checker's count to a count of inputs. Import CompactCheck.Kit;
   > CompactCheck/Kit/Example.lean shows two loops proved with it.

   Without the option nothing changes: the surface, its digest and the prompt are what they were, so a run
   stays comparable with the runs before it. A proof that uses the kit in such a run is not counted (the
   `offered` check), as with any constant of the library the run does not show.
3. A run that asks for the kit on a Lean project without it does not start.

## Not decided here

Whether the next runs turn it on. Turning it on changes what the agent is given, so a run with it is not
comparable with one without it on the time and budget it spends on infrastructure.

## The graph and the endings (11 December 2026)

The user, on a survey of everything the agents wrote in 22 runs (510 distinct Lean files): "definitely do
this". After program logic (about 70% of their lines, now in the kit), the largest kind left was the graph's
semantics: 518 theorems in 18 runs about what `matmul`, broadcasting, indexing and softmax return on tensors
of known shape, and the network's closed form built from them; and 76 in 10 runs about right answers from
the logits. Three files more, offered with the same option:

- `Kit/Graph.lean`: tensors written as functions of their multi-indices (`Tensor.ofFn`, the form in which
  `Semantics.lean` defines every operation), `ravel` and `unravel` inverse on what is in bounds, every
  operation on `ofFn` arguments as an `ofFn` (broadcasting in general, products of two matrices and of a
  batch by a matrix, indexing, transpose, softmax, `map`, the inputs), running a graph one operation at a
  time, and `Correct` and `CorrectAt` from the label's margins.
- `Kit/GraphExample.lean`: the output of a small graph on real inputs, one operation at a time.
- `Kit/Real.lean`: the endings of a proof on real inputs through the probability of a set of inputs
  (`cellsBound_of_measureReal_le`, `wrongCellsBound_of_measureReal_le`), beside `cellsBound_of_le` for
  counts of cells, and `probCorrect_eq`: the probability as Mathlib's standard normal measure (the
  surface does not show `Normal.lean`, where `stdNormalVec` is defined).

The references line names the new files. Like the rest of the kit they say nothing about a network or a
method, and no file matches an expression the minimal surface forbids (checked by the test).
