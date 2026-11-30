import Candidate.Box
import Candidate.BoxMath

namespace Candidate.Box

open CompactCheck Candidate.Cell Candidate.BoxMath

theorem unit2_run {acc v : Q} {name : String} {j : Nat} {env : Env} {t : Tensor ℚ} (c : Cost)
    (ht : List.lookup name env.weights = some t) (hj : j < t.data.size) :
    (unit2 Interp.counting acc v name j).run env c =
      some ((⟨acc.val + v.val * t.get j⟩, ⟨max (acc.val + v.val * t.get j) 0⟩), (c.add "c" 1).add "c" 1) := by
  simp only [unit2, Interp.counting_bind, CostM.run_bind, CostM.weight_run_of_lookup c ht hj,
    CostM.qmuladd, CostM.qmax, Interp.counting_pure, CostM.run_pure]
  rw [Tensor.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]

theorem layer1_spec {v0 : Q} {env : Env} {c c' : Cost} {r : List Q × (Nat → Q)} {ti : Tensor ℚ}
    (hi : List.lookup "input" env.weights = some ti) (hni : ti.data.size = 4)
    (h : (layer1 Interp.counting v0).run env c = some (r, c')) :
    r.1.map Q.val = [pre1 ti v0.val 0, pre1 ti v0.val 1, pre1 ti v0.val 2, pre1 ti v0.val 3] ∧
      ∀ j, j < 4 → (r.2 j).val = h1q ti v0.val j := by
  simp only [layer1, Interp.counting_bind, CostM.run_bind, Interp.counting_pure, CostM.run_pure,
    unit2_run (j := 0) _ hi (by omega), unit2_run (j := 1) _ hi (by omega),
    unit2_run (j := 2) _ hi (by omega), unit2_run (j := 3) _ hi (by omega),
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, -⟩ := h
  subst hr
  refine ⟨rfl, fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem layerN_spec {hf : Nat → Q} {v : Q} {env : Env} {c c' : Cost} {r : List Q × (Nat → Q)} {ti tr : Tensor ℚ}
    (hi : List.lookup "input" env.weights = some ti) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" env.weights = some tr) (hnr : tr.data.size = 16)
    (h : (layerN Interp.counting hf v).run env c = some (r, c')) :
    r.1.map Q.val = [dotq (fun i => (hf i).val) tr 0 + v.val * ti.get 0, dotq (fun i => (hf i).val) tr 1 + v.val * ti.get 1,
      dotq (fun i => (hf i).val) tr 2 + v.val * ti.get 2, dotq (fun i => (hf i).val) tr 3 + v.val * ti.get 3] ∧
      ∀ j, j < 4 → (r.2 j).val = max (dotq (fun i => (hf i).val) tr j + v.val * ti.get j) 0 := by
  simp only [layerN, Interp.counting_bind, CostM.run_bind, Interp.counting_pure, CostM.run_pure,
    dot_run (j := 0) _ hr (by omega), dot_run (j := 1) _ hr (by omega),
    dot_run (j := 2) _ hr (by omega), dot_run (j := 3) _ hr (by omega),
    unit2_run (j := 0) _ hi (by omega), unit2_run (j := 1) _ hi (by omega),
    unit2_run (j := 2) _ hi (by omega), unit2_run (j := 3) _ hi (by omega),
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, -⟩ := h
  subst hr
  refine ⟨rfl, fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem minL_spec {env : Env} : ∀ (xs : List Q) (x : Q) (c c' : Cost) (r : Q),
    (minL Interp.counting x xs).run env c = some (r, c') → r.val ≤ x.val ∧ ∀ y ∈ xs, r.val ≤ y.val
  | [], x, c, c', r, h => by
    simp only [minL, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨le_rfl, by simp⟩
  | y :: ys, x, c, c', r, h => by
    simp only [minL, Interp.counting_bind, CostM.run_bind, Interp.counting_min, CostM.qmin] at h
    have ih := minL_spec ys ⟨min x.val y.val⟩ _ c' r h
    refine ⟨le_trans ih.1 (min_le_left _ _), fun z hz => ?_⟩
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_trans ih.1 (min_le_right _ _)
    · exact ih.2 z hz

theorem maxL_spec {env : Env} : ∀ (xs : List Q) (x : Q) (c c' : Cost) (r : Q),
    (maxL Interp.counting x xs).run env c = some (r, c') → x.val ≤ r.val ∧ ∀ y ∈ xs, y.val ≤ r.val
  | [], x, c, c', r, h => by
    simp only [maxL, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨le_rfl, by simp⟩
  | y :: ys, x, c, c', r, h => by
    simp only [maxL, Interp.counting_bind, CostM.run_bind, Interp.counting_max, CostM.qmax] at h
    have ih := maxL_spec ys ⟨max x.val y.val⟩ _ c' r h
    refine ⟨le_trans (le_max_left _ _) ih.1, fun z hz => ?_⟩
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_trans (le_max_right _ _) ih.1
    · exact ih.2 z hz

theorem signConst_spec {env : Env} {xs : List Q} {c c' : Cost}
    (h : (signConst Interp.counting xs).run env c = some (true, c')) : SignC (xs.map Q.val) := by
  cases xs with
  | nil => exact Or.inl (by simp)
  | cons x xs =>
    simp only [signConst, Interp.counting_bind, CostM.run_bind] at h
    split at h
    · rename_i mn c1 hmn
      split at h
      · rename_i mx c2 hmx
        simp only [Interp.counting_muladd, CostM.qmuladd, Interp.counting_le, CostM.qle, Interp.counting_zero,
          Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
        have hp : 0 ≤ mn.val * mx.val := by have := h.1; simpa using this
        obtain ⟨hmn1, hmn2⟩ := minL_spec xs x _ _ _ hmn
        obtain ⟨hmx1, hmx2⟩ := maxL_spec xs x _ _ _ hmx
        rcases le_or_gt 0 mn.val with hm | hm
        · left
          intro y hy
          simp only [List.map_cons, List.mem_cons, List.mem_map] at hy
          rcases hy with rfl | ⟨z, hz, rfl⟩
          · exact le_trans hm hmn1
          · exact le_trans hm (hmn2 z hz)
        · right
          have hx : mx.val ≤ 0 := by
            by_contra hc
            push_neg at hc
            have := mul_neg_of_neg_of_pos hm hc
            linarith
          intro y hy
          simp only [List.map_cons, List.mem_cons, List.mem_map] at hy
          rcases hy with rfl | ⟨z, hz, rfl⟩
          · exact le_trans hmx1 hx
          · exact le_trans (hmx2 z hz) hx
      · cases h
    · cases h

theorem signsOK_spec {env : Env} {ps : List (List Q)} {c c' : Cost}
    (h : (signsOK Interp.counting ps).run env c = some (true, c')) :
    ∀ j, j < 4 → SignC (ps.map fun p => (p.getD j ⟨0⟩).val) := by
  simp only [signsOK, Interp.counting_bind, CostM.run_bind, Interp.counting_zero] at h
  split at h
  · rename_i b0 c0 h0
    split at h
    · rename_i b1 c1 h1
      split at h
      · rename_i b2 c2 h2
        split at h
        · rename_i b3 c3 h3
          simp only [Interp.counting_band_run, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at h
          obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := h.1
          subst hb0 hb1 hb2 hb3
          have s0 := signConst_spec h0
          have s1 := signConst_spec h1
          have s2 := signConst_spec h2
          have s3 := signConst_spec h3
          simp only [List.map_map] at s0 s1 s2 s3
          intro j hj
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
          · exact s0
          · exact s1
          · exact s2
          · exact s3
        · cases h
      · cases h
    · cases h
  · cases h

theorem dotc_spec {env : Env} {cf hf : Nat → Q} {c c' : Cost} {r : Q}
    (h : (dotc Interp.counting cf hf).run env c = some (r, c')) :
    r.val = dsum (fun j => (cf j).val) (fun j => (hf j).val) := by
  simp only [dotc, Interp.counting_bind, CostM.run_bind, Interp.counting_muladd, CostM.qmuladd, Interp.counting_zero,
    Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  rfl

theorem diffOK_spec {env : Env} {c1 c2 hf : Nat → Q} {c c' : Cost}
    (h : (diffOK Interp.counting c1 c2 hf).run env c = some (true, c')) :
    0 < dsum (fun j => (c1 j).val) (fun j => (hf j).val) ∧ 0 < dsum (fun j => (c2 j).val) (fun j => (hf j).val) := by
  simp only [diffOK, Interp.counting_bind, CostM.run_bind] at h
  split at h
  · rename_i d1 k1 h1
    split at h
    · rename_i d2 k2 h2
      simp only [Interp.counting_lt, CostM.qlt, Interp.counting_zero, Interp.counting_band_run, Option.some.injEq,
        Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← dotc_spec h1, ← dotc_spec h2]
      exact h.1
    · cases h
  · cases h

theorem cvec_spec {env : Env} {lab m : Nat} {c c' : Cost} {cv : Nat → Q} {tro : Tensor ℚ}
    (ho : List.lookup "readout" env.weights = some tro) (hno : tro.data.size = 12) (hl : lab < 3) (hm : m < 3)
    (h : (cvec Interp.counting lab m).run env c = some (cv, c')) :
    ∀ j, j < 4 → (cv j).val = tro.get (lab * 4 + j) - tro.get (m * 4 + j) := by
  simp only [cvec, Interp.counting_bind, CostM.run_bind, Interp.counting_pure, CostM.run_pure,
    CostM.weight_run_of_lookup c ho (show lab * 4 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show lab * 4 + 1 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show lab * 4 + 2 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show lab * 4 + 3 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show m * 4 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show m * 4 + 1 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show m * 4 + 2 < tro.data.size by omega),
    CostM.weight_run_of_lookup c ho (show m * 4 + 3 < tro.data.size by omega),
    Interp.counting_sub, CostM.qsub, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  intro j hj
  have e : ∀ i (hi : i < tro.data.size), tro.data[i]'hi = tro.get i := fun i hi => by
    rw [Tensor.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · show tro.data[lab * 4] - tro.data[m * 4] = _
    rw [e _ (by omega), e _ (by omega), Nat.add_zero, Nat.add_zero]
  · show tro.data[lab * 4 + 1] - tro.data[m * 4 + 1] = _
    rw [e _ (by omega), e _ (by omega)]
  · show tro.data[lab * 4 + 2] - tro.data[m * 4 + 2] = _
    rw [e _ (by omega), e _ (by omega)]
  · show tro.data[lab * 4 + 3] - tro.data[m * 4 + 3] = _
    rw [e _ (by omega), e _ (by omega)]

theorem band8_spec {env : Env} {a b c d e f g k : Bool} {c0 c' : Cost}
    (h : (band8 Interp.counting a b c d e f g k).run env c0 = some (true, c')) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true ∧ k = true := by
  simp only [band8, Interp.counting_bind, CostM.run_bind, Interp.counting_band_run, Option.some.injEq,
    Prod.mk.injEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hk⟩ := h.1
  exact ⟨ha, hb, hc, hd, he, hf, hg, hk⟩

end Candidate.Box
