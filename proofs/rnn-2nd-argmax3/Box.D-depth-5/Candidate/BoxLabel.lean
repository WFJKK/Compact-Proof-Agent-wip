import Candidate.Box

namespace Candidate.Box

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0

theorem label_eq (k0 k1 k2 : Nat) : task.label [k0, k1, k2] = secondArgmaxLabel [k0, k1, k2] := rfl

theorem label_012 {k0 k1 k2 : Nat} (h01 : k0 < k1) (h12 : k1 < k2) : task.label [k0, k1, k2] = 1 := by
  rw [label_eq]
  have h02 : k0 < k2 := by omega
  simp [secondArgmaxLabel, SecondArgmax.rankOf, SecondArgmax.ranksAbove, List.range_succ, List.find?_cons,
    List.filter_cons, h01, h12, h02, Nat.lt_asymm h01, Nat.lt_asymm h12, Nat.lt_asymm h02,
    Nat.ne_of_lt h01, Nat.ne_of_lt h12, Nat.ne_of_lt h02, Nat.ne_of_gt h01, Nat.ne_of_gt h12, Nat.ne_of_gt h02]

theorem label_021 {k0 k1 k2 : Nat} (h02 : k0 < k2) (h21 : k2 < k1) : task.label [k0, k1, k2] = 2 := by
  rw [label_eq]
  have h01 : k0 < k1 := by omega
  simp [secondArgmaxLabel, SecondArgmax.rankOf, SecondArgmax.ranksAbove, List.range_succ, List.find?_cons,
    List.filter_cons, h01, h21, h02, Nat.lt_asymm h01, Nat.lt_asymm h21, Nat.lt_asymm h02,
    Nat.ne_of_lt h01, Nat.ne_of_lt h21, Nat.ne_of_lt h02, Nat.ne_of_gt h01, Nat.ne_of_gt h21, Nat.ne_of_gt h02]

theorem label_102 {k0 k1 k2 : Nat} (h10 : k1 < k0) (h02 : k0 < k2) : task.label [k0, k1, k2] = 0 := by
  rw [label_eq]
  have h12 : k1 < k2 := by omega
  simp [secondArgmaxLabel, SecondArgmax.rankOf, SecondArgmax.ranksAbove, List.range_succ, List.find?_cons,
    List.filter_cons, h10, h12, h02, Nat.lt_asymm h10, Nat.lt_asymm h12, Nat.lt_asymm h02,
    Nat.ne_of_lt h10, Nat.ne_of_lt h12, Nat.ne_of_lt h02, Nat.ne_of_gt h10, Nat.ne_of_gt h12, Nat.ne_of_gt h02]

theorem label_120 {k0 k1 k2 : Nat} (h12 : k1 < k2) (h20 : k2 < k0) : task.label [k0, k1, k2] = 2 := by
  rw [label_eq]
  have h10 : k1 < k0 := by omega
  simp [secondArgmaxLabel, SecondArgmax.rankOf, SecondArgmax.ranksAbove, List.range_succ, List.find?_cons,
    List.filter_cons, h10, h12, h20, Nat.lt_asymm h10, Nat.lt_asymm h12, Nat.lt_asymm h20,
    Nat.ne_of_lt h10, Nat.ne_of_lt h12, Nat.ne_of_lt h20, Nat.ne_of_gt h10, Nat.ne_of_gt h12, Nat.ne_of_gt h20]

theorem label_201 {k0 k1 k2 : Nat} (h20 : k2 < k0) (h01 : k0 < k1) : task.label [k0, k1, k2] = 0 := by
  rw [label_eq]
  have h21 : k2 < k1 := by omega
  simp [secondArgmaxLabel, SecondArgmax.rankOf, SecondArgmax.ranksAbove, List.range_succ, List.find?_cons,
    List.filter_cons, h20, h01, h21, Nat.lt_asymm h20, Nat.lt_asymm h01, Nat.lt_asymm h21,
    Nat.ne_of_lt h20, Nat.ne_of_lt h01, Nat.ne_of_lt h21, Nat.ne_of_gt h20, Nat.ne_of_gt h01, Nat.ne_of_gt h21]

theorem label_210 {k0 k1 k2 : Nat} (h21 : k2 < k1) (h10 : k1 < k0) : task.label [k0, k1, k2] = 1 := by
  rw [label_eq]
  have h20 : k2 < k0 := by omega
  simp [secondArgmaxLabel, SecondArgmax.rankOf, SecondArgmax.ranksAbove, List.range_succ, List.find?_cons,
    List.filter_cons, h20, h10, h21, Nat.lt_asymm h20, Nat.lt_asymm h10, Nat.lt_asymm h21,
    Nat.ne_of_lt h20, Nat.ne_of_lt h10, Nat.ne_of_lt h21, Nat.ne_of_gt h20, Nat.ne_of_gt h10, Nat.ne_of_gt h21]

theorem chamber_spec {a0 a1 a2 s lab m1 m2 : Nat} (h : chamber a0 a1 a2 s = some (lab, m1, m2)) :
    lab < 3 ∧ m1 < 3 ∧ m2 < 3 ∧ (∀ m, m < 3 → m ≠ lab → m = m1 ∨ m = m2) ∧
    ∀ k0 k1 k2, a0 ≤ k0 → k0 < a0 + s → a1 ≤ k1 → k1 < a1 + s → a2 ≤ k2 → k2 < a2 + s →
      task.label [k0, k1, k2] = lab := by
  unfold chamber at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h
  · exact ⟨by omega, by omega, by omega, by omega, fun k0 k1 k2 _ _ _ _ _ _ => label_012 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, fun k0 k1 k2 _ _ _ _ _ _ => label_021 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, fun k0 k1 k2 _ _ _ _ _ _ => label_102 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, fun k0 k1 k2 _ _ _ _ _ _ => label_120 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, fun k0 k1 k2 _ _ _ _ _ _ => label_201 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, fun k0 k1 k2 _ _ _ _ _ _ => label_210 (by omega) (by omega)⟩

end Candidate.Box
