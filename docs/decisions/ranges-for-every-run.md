# Every run gets arithmetic on ranges, and no run gets a rule about its network (3 December 2026)

## What happened

The first run on real inputs, `rnn-2nd-argmax3-real-ptl-1`, certified 94.14% of the probability at 0.750% of B.
Its audit found the proof sound. It also found that the run had been given more than the runs on tokens:

- A ready-made rule for one cell (the Lean service's `Interp.rcell`), callable from a checker, with one sentence
  saying that it "bounds every operation of the network over the cell" and with the proof of its outer step.
  For a network on tokens the unit of brute force is one input, and the rule for it is a forward pass. For a
  network on real inputs the unit is a cell, an infinite set, and the rule for it has to bound the network over
  a box of numbers: that is interval arithmetic applied to the network.
- The task in words, in the prompt.

The run did the opposite of what we want to give. The model-specific part was supplied (the rule that pushes
bounds through this network and returns a verdict for a cell). The general part was hidden (the rules for
computing with bounds, and their proofs, were inside the rule's files, which the run did not show). The agent
read the two shown files three times and wrote its own, sharper arithmetic (affine forms). Its locked checker
does not call the rule.

## The decision

By the user, 3 December 2026: every agent always receives interval arithmetic, but not for the specific model.

1. Supplied to every run, on tokens and on real inputs: arithmetic on ranges. A range is a pair of numbers, a
   lower and an upper bound of some number. The Lean service's `RangeOps.lean` has the counted computations a
   checker may call (`I.radd`, `I.rsub`, `I.rscale`, `I.rmuladd`, `I.rmul`, `I.rmax`, `I.rmin`, `I.rrelu`,
   `I.rexp`, `I.rlt`, `I.rle`), each built from the counted language's own operations and charged what they
   are charged. `Ranges.lean` has the rules as mathematics, the proofs that they are right for real numbers
   (`InRange`), and what each counted computation returns. For example

       x in (a.lo, a.hi), y in (b.lo, b.hi)   gives   x + y in (a.lo + b.lo, a.hi + b.hi)

   None of them takes a graph, a task or a group of inputs. Both files are shown whole and pasted into every
   prompt (the surface's `pasted`).
2. Not supplied to any minimal-knowledge run: a rule that applies bounds to the network or returns a verdict
   for an input group. On real inputs that is the rule for one cell. Since the service's policy v21 it is a
   maximum-knowledge rule: the minimal-real surface does not show it, and the service refuses to score a
   minimal-knowledge checker that calls it.
3. A run on real inputs keeps the mathematics about its inputs, which says nothing about the weights: the
   bins, the table of cut-point bounds (`BinTables.lean`) and what it says of one number of one bin
   (`CutPoints.lean`: `lo[j - 1] < x ≤ hi[j]`), counting cells and the theorem that a count bounds the
   probability. Those two files are new: before, this was inside the rule's files.
4. The prompt does not say which output is correct (already decided the same day: `open_lane.task_text`).

## What follows

- Brute force on real inputs is a price, not a supplied proof. B is unchanged: every cell at what the rule for
  one cell charges (154 on the 3-number network). So a length as a share of B compares between the first run
  and later ones. The prompt calls it the cell-by-cell price.
- The worked example of a run on real inputs (`rnn_real_tiny_start`) goes through every cell of a small network
  with a test of one cell that accepts none. It certifies nothing. It shows the loop, the counting and the
  soundness theorem, and what a test has to establish (`cellOk_right`).
- The real-input prompt templates are version 2 (`core/open_lane/real_inputs.py`): the three passages that
  spoke of the rule are rewritten.
- The runs so far were on another footing. The linear and attention runs had no arithmetic on ranges, and the
  first run on real inputs had the rule for one cell. To compare like with like they are run again:
  `linear-max4-ptl-3`, `attn-max4-ptl-2`, `rnn-2nd-argmax3-real-ptl-2`, and `rnn-2nd-argmax10-real-ptl-1` for
  the first time.

## What this does not settle

- With ranges in hand, agents will lean towards proofs by bounds over groups of inputs. That is a method we
  now hand over in general form. What stays the agent's own is how to group the inputs and how to follow its
  network with bounds that are tight enough.
- B on real inputs is the price of a proof that would certify about 69% of the 3-number network and nothing of
  the 10-number network. A brute-force proof in Lean with a tight test of one cell does not exist yet.
