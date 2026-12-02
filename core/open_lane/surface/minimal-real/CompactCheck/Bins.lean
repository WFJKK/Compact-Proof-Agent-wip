-- [excerpt] CompactCheck/Bins.lean as this run offers it: every line but one of its imports.
import Mathlib.Basic.Real.Basic

/-!
# Bins of the real line

`K` bins cut the real line at `K - 1` points `q 1 < ... < q (K - 1)`: bin 0 is everything up to the first
cut point, bin `K - 1` everything above the last, and bin `j` in between lies above cut point `j` and up to
cut point `j + 1`. This file has the bins and what follows from the cut points' order alone;
`Normal.lean` takes the cut points where each bin has probability `1 / K` under the standard normal.
-/

namespace CompactCheck.Normal

open Set

variable {K : ℕ} {q : ℕ → ℝ}

/-- Bin `j` of `K`: the numbers up to the first cut point (`j = 0`), above the last one (`j = K - 1`), or
    between cut points `j` and `j + 1`, the upper one included. -/
def bin (K : ℕ) (q : ℕ → ℝ) (j : ℕ) : Set ℝ :=
  if j = 0 then Iic (q 1) else if j + 1 = K then Ioi (q j) else Ioc (q j) (q (j + 1))

/-- The cut points increase. -/
def Increasing (K : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ i j, 0 < i → i < j → j < K → q i < q j

/-- A number of bin `j` is above cut point `j`, if there is one below the bin. -/
theorem lt_of_mem_bin {j : ℕ} {x : ℝ} (hx : x ∈ bin K q j) (hj : 0 < j) : q j < x := by
  unfold bin at hx
  split_ifs at hx with h0 h1
  · omega
  · exact hx
  · exact hx.1

/-- A number of bin `j` is at most cut point `j + 1`, if there is one above the bin. -/
theorem le_of_mem_bin {j : ℕ} {x : ℝ} (hx : x ∈ bin K q j) (hj : j + 1 < K) : x ≤ q (j + 1) := by
  unfold bin at hx
  split_ifs at hx with h0 h1
  · subst h0
    exact hx
  · omega
  · exact hx.2

/-- Numbers of a lower bin are smaller than numbers of a higher bin. -/
theorem bin_lt (h : Increasing K q) {i j : ℕ} (hij : i < j) (hj : j < K) {x y : ℝ}
    (hx : x ∈ bin K q i) (hy : y ∈ bin K q j) : x < y := by
  have hx' : x ≤ q (i + 1) := le_of_mem_bin hx (by omega)
  have hy' : q j < y := lt_of_mem_bin hy (by omega)
  have hq : q (i + 1) ≤ q j := by
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · exact (h (i + 1) j (by omega) h' hj).le
    · have he : i + 1 = j := by omega
      rw [he]
  exact lt_of_le_of_lt (hx'.trans hq) hy'

end CompactCheck.Normal
