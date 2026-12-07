"""What changes in a run on a network that reads real numbers (open_lane.inputs real; core/inputs.py, encoding real).

Such a network has no finite list of inputs. Its proofs count cells, one bin per position of bins of equal
probability of the standard normal distribution, and a count n claims n / (the number of cells) <= P(the network
answers correctly); a cell counts only if every real input in it is answered correctly (the Lean service's
docs/REAL_INPUTS.md). The service asks a checker on such a network for soundness under the table of cut-point
bounds in the weights, and runs it compiled (open_lane.instance compiled).

The run's prompt templates are the compiled run's (core.open_lane.workflow) with the passages about inputs,
brute force and the specification rewritten and nothing else moved: PASSAGES, applied by `rewrite`, and a test
checks that each real template is its token template rewritten so (tests/test_real_inputs_prompt.py).

Version 2 of the real templates (3 December 2026). The first run on real inputs was given a ready-made rule for
one cell, and version 1 spoke of it in three passages (the longest proof, B, the worked
example). That rule bounds the network over a cell, which is a method applied to the network, so runs no longer
get it (docs/decisions/ranges-for-every-run.md): B is a price, every cell at what one cell cost under that rule,
and the worked example goes through every cell with a test that accepts none.
"""

from __future__ import annotations

# The compiled run's templates and the real-input templates made from them.
TEMPLATES = {"open_lane_discovery_v2": "open_lane_discovery_real_v2",
             "open_lane_formalization_v2": "open_lane_formalization_real_v2",
             "open_lane_v7": "open_lane_real_v2"}

# (the token template's text, the real template's), in the order they are applied; each old text occurs in a
# template at most once, and every one occurs in at least one template.
PASSAGES = [
    ("""We want a machine-checked lower bound on the network's accuracy: a
theorem that it answers at least N of its inputs correctly, and a proof
whose checking is as short as possible. Brute force, checking every
input, is the longest proof. The better you understand how the network
computes, the more checking your proof can skip. Anything you can prove
is allowed: there is no fixed list of argument shapes.""",
     """We want a machine-checked lower bound on the network's accuracy: a
theorem that, its input being independent standard normal numbers, it
answers correctly with probability at least N / C, and a proof whose
checking is as short as possible. The count N is of cells: each
number's line is cut into bins of equal probability (the cut points
are the normal's quantiles), a cell is one bin per position, there are
C cells of probability 1 / C each, and a cell counts only if the
network answers every real input in it correctly. Settling every cell
one at a time is the longest proof the score prices (B below); no
test of a cell is supplied. The better you understand how the network
computes, the more checking your proof can skip. Anything you can
prove is allowed: there is no fixed list of argument shapes."""),
    ("""The network of this session, with the number of inputs it answers
correctly (what a complete proof certifies), E (the cost of reading the
weights) and B (the cost of brute force):""",
     """The network of this session, with its probability of answering
correctly as a number of cells (that probability times the number of
cells, estimated from drawn real inputs: no count reaches it, since a
cell whose inputs do not all have one label is never right
everywhere), E (the cost of reading the weights, the table of cut
points included) and B (the price of settling every cell one at a
time: per cell, twice the network's operations on one input and the
final comparison):"""),
    ("""The Lean project CompactCheck defines the network's computation over the
rationals and the reals and what "correct" means (Spec.lean). For every
network the service generates a protected module with the network:""",
     """The Lean project CompactCheck defines the network's computation on real
numbers (SemanticsReal.lean), what "correct" means (CorrectReal.lean),
the probability of a correct answer and what a count of cells claims
(SpecReal.lean). For every network the service generates a protected
module with the network:"""),
    ("""`task`, and never mention the weights: what you prove holds for every
weight.""",
     """`task`, and never mention the weights: what you prove holds for every
weight that holds a right table of cut-point bounds."""),
    ("""1. Soundness, which is mathematics. You write a checker `D` (next
   section) and prove that, whatever the weights, it never counts more
   inputs than the network answers correctly. The service compiles your""",
     """1. Soundness, which is mathematics. You write a checker `D` (next
   section) and prove that, whatever the weights, as long as their
   table of cut-point bounds is right, the count it returns bounds the
   probability of a correct answer. The service compiles your"""),
    ("""By your soundness theorem the count the run returns is a proved lower
bound on the number of inputs the network answers correctly. A proof""",
     """Before the run the service tests the network's table of cut-point
bounds in exact arithmetic (quantileBoundsOk), which makes the table
hypothesis true of the network. By your soundness theorem the count
the run returns, divided by the number of cells, is then a proved
lower bound on the probability of a correct answer. A proof"""),
    ("""The specification, from Spec.lean:
{SPEC}""",
     """The specification on real inputs, from CorrectReal.lean and
SpecReal.lean (CellCount.lean has `CellRight` and `numCellsRight`,
which count cells as `numCorrect` counts inputs on tokens):
{SPEC}"""),
    ("""    theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task""",
     """    theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        QuantileBounds task.bins w →
        CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task

A checker that counts cells proves `n ≤ numCellsRight graph w task` as a
checker on tokens proves `n ≤ numCorrect graph w task`, and ends with
`cellsBound_of_le` (SpecReal.lean); the claim itself is a probability,
and any proof of it is allowed."""),
    ("""(which inputs go into which
group, where a loop stops)""",
     """(which cells go into which
group, where a loop stops)"""),
    ("""at most 4 per input plus""", """at most 4 per cell plus"""),
    ("""    theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task""",
     """    theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
        QuantileBounds task.bins w →
        CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task"""),
    ("""prove your lemmas for every list of inputs or indices and""",
     """prove your lemmas for every list of cells or indices and"""),
    ("""A worked example, a scored brute-force proof (the baseline you should
beat): its checker and its soundness theorem are all of it.""",
     """A worked example, a scored proof that goes through every cell with a
test of one cell that accepts none, so it certifies nothing: its
checker and its soundness theorem are all of it. What establishes
that the network is right on a cell is yours to build."""),
    ("""- Test each candidate's sufficient conditions on every input you can,""",
     """- Test each candidate's sufficient conditions on every cell you can,"""),
]


def rewrite(text: str) -> str:
    """A token template's text as the real-input template has it: every passage of PASSAGES that the text holds,
    rewritten."""
    for old, new in PASSAGES:
        if text.count(old) > 1:
            raise ValueError(f"a passage occurs more than once: {old[:60]!r}")
        text = text.replace(old, new)
    return text
