import Protected.N_rnn_2nd_argmax10_real_k1024_s5
import CompactCheck.SpecReal
import CompactCheck.CountedOps
import CompactCheck.RangeOps

/-!
# A probe for the dry start: arithmetic on ranges with the network's table, and no cell counted

Not a proof of anything worth having: it certifies none of the 2^100 cells. Its use is to see, before a run,
that the Lean service exports this network on real inputs, tests its table of cut-point bounds, compiles a
module against it, checks a soundness theorem under that table, runs the compiled checker and scores it, and
how long that takes.

The checker reads the table (`bin_lo`, `bin_hi`) and, for each of the first 32 inner bins paired with every
inner bin, computes the range of one bin's numbers plus the first input weight times the other's
(`I.rmuladd`, 6 operations): 32 x 1,022 x 6 = 196,224 operations at 1,024 bins. The range operations are the
ones every run is given (RangeOps.lean); the probe applies them to nothing of the network but its first input
weight. Until 3 December 2026 the probe ran the rule for one cell, which runs are no longer given.
-/

namespace Candidate.Probe

open CompactCheck Protected.N_rnn_2nd_argmax10_real_k1024_s5

/-- The range of the numbers of the inner bin `j`, from the table: above the lower bound of cut point `j`, at
    most the upper bound of cut point `j + 1`. -/
def binRange (I : Interp) (j : Nat) : I.M (I.V × I.V) := do
  let lo ← I.weight "bin_lo" (j - 1)
  let hi ← I.weight "bin_hi" j
  pure (lo, hi)

/-- For the bins `k, k + 1, ...` (`n` of them): the range `a` plus the number `w` times the bin's range. -/
def inner (I : Interp) (w : I.V) (a : I.V × I.V) : Nat → Nat → I.M Unit
  | _, 0 => pure ()
  | k, n + 1 => do
    let b ← binRange I k
    let _ ← I.rmuladd "probe" a w b
    inner I w a (k + 1) n

/-- For the bins `j, j + 1, ...` (`n` of them): `inner` over all `m` inner bins. -/
def outer (I : Interp) (w : I.V) (m : Nat) : Nat → Nat → I.M Unit
  | _, 0 => pure ()
  | j, n + 1 => do
    let a ← binRange I j
    inner I w a 1 m
    outer I w m (j + 1) n

/-- The checker: arithmetic on the ranges of the first 32 inner bins, each with every inner bin, and no cell
    counted. -/
def D : Checker := fun I => do
  let w ← I.weight "input" 0
  outer I w (task.bins - 2) 1 (min 32 (task.bins - 2))
  pure I.nzero

/-- Soundness, for every weight that holds a right table of cut-point bounds: the count is 0, which bounds any
    probability. -/
theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro w c n cost hq h
  apply cellsBound_of_le hq
  rw [CostM.exec, D] at h
  simp only [Interp.counting_bind, Interp.counting_pure, CostM.run_bind, CostM.run_pure] at h
  split at h
  · split at h
    · simp only [Interp.counting_nzero, Option.some.injEq, Prod.mk.injEq] at h
      omega
    · cases h
  · cases h

end Candidate.Probe
