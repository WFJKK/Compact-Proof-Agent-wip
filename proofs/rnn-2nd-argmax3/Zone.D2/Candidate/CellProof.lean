import Candidate.Cell

namespace Candidate.Cell

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Sem

/-! ## Closed forms over ℚ in the checker's association -/

def h1q (ti : Tensor ℚ) (v0 : ℚ) (j : Nat) : ℚ := max (0 + v0 * ti.get j) 0
def dotq (f : Nat → ℚ) (t : Tensor ℚ) (j : Nat) : ℚ :=
  0 + f 0 * t.get (j * 4) + f 1 * t.get (j * 4 + 1) + f 2 * t.get (j * 4 + 2) + f 3 * t.get (j * 4 + 3)
def h2q (ti tr : Tensor ℚ) (v0 v1 : ℚ) (j : Nat) : ℚ := max (dotq (h1q ti v0) tr j + v1 * ti.get j) 0
def Bq (ti tr : Tensor ℚ) (v0 v1 : ℚ) (j : Nat) : ℚ := dotq (h2q ti tr v0 v1) tr j
def h3q (ti tr : Tensor ℚ) (v0 v1 v2 : ℚ) (j : Nat) : ℚ := max (Bq ti tr v0 v1 j + v2 * ti.get j) 0
def Lq (ti tr tro : Tensor ℚ) (v0 v1 v2 : ℚ) (m : Nat) : ℚ := dotq (h3q ti tr v0 v1 v2) tro m

/-! ## Run equations -/

theorem unit_run {acc v : Q} {name : String} {j : Nat} {env : Env} {t : Tensor ℚ} (c : Cost)
    (ht : List.lookup name env.weights = some t) (hj : j < t.data.size) :
    (unit Interp.counting acc v name j).run env c =
      some (⟨max (acc.val + v.val * t.get j) 0⟩, (c.add "c" 1).add "c" 1) := by
  simp only [unit, Interp.counting_bind, CostM.run_bind, CostM.weight_run_of_lookup c ht hj,
    CostM.qmuladd, CostM.qmax]
  rw [Tensor.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]

theorem dot_run {hf : Nat → Q} {name : String} {j : Nat} {env : Env} {t : Tensor ℚ} (c : Cost)
    (ht : List.lookup name env.weights = some t) (hj : j * 4 + 3 < t.data.size) :
    (dot Interp.counting hf name j).run env c =
      some (⟨dotq (fun i => (hf i).val) t j⟩, (((c.add "c" 1).add "c" 1).add "c" 1).add "c" 1) := by
  simp only [dot, Interp.counting_bind, CostM.run_bind,
    CostM.weight_run_of_lookup c ht (show j * 4 < t.data.size by omega),
    CostM.weight_run_of_lookup c ht (show j * 4 + 1 < t.data.size by omega),
    CostM.weight_run_of_lookup c ht (show j * 4 + 2 < t.data.size by omega),
    CostM.weight_run_of_lookup c ht hj, CostM.qmuladd, Interp.counting_zero, dotq]
  simp only [Tensor.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j * 4 < t.data.size by omega),
    Array.getElem?_eq_getElem (show j * 4 + 1 < t.data.size by omega),
    Array.getElem?_eq_getElem (show j * 4 + 2 < t.data.size by omega),
    Array.getElem?_eq_getElem hj, Option.getD_some]

theorem getD4 (a b c d z : Q) : ∀ j, j < 4 → ([a, b, c, d].getD j z).val = [a.val, b.val, c.val, d.val].getD j 0
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem pairB_spec {v0 v1 : Q} {env : Env} {c c' : Cost} {B : Nat → Q} {ti tr : Tensor ℚ}
    (hi : List.lookup "input" env.weights = some ti) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" env.weights = some tr) (hnr : tr.data.size = 16)
    (h : (pairB Interp.counting v0 v1).run env c = some (B, c')) :
    ∀ j, j < 4 → (B j).val = Bq ti tr v0.val v1.val j := by
  simp only [pairB, Interp.counting_bind, CostM.run_bind, Interp.counting_pure, CostM.run_pure,
    unit_run (j := 0) _ hi (by omega), unit_run (j := 1) _ hi (by omega),
    unit_run (j := 2) _ hi (by omega), unit_run (j := 3) _ hi (by omega),
    dot_run (j := 0) _ hr (by omega), dot_run (j := 1) _ hr (by omega),
    dot_run (j := 2) _ hr (by omega), dot_run (j := 3) _ hr (by omega),
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hB, -⟩ := h
  intro j hj
  rw [← hB]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, Bq, h2q, h1q, dotq, Interp.counting_zero]

theorem getD4Q (a b c d : ℚ) (i : Nat) :
    (([⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩] : List Q).getD i ⟨0⟩).val = [a, b, c, d].getD i 0 := by
  rcases i with _ | _ | _ | _ | i <;> rfl

/-- The logits a cell computes from `B` and `v2`. -/
def Lc (B : Nat → Q) (v2 : Q) (ti tro : Tensor ℚ) (m : Nat) : ℚ :=
  dotq (fun i => [max ((B 0).val + v2.val * ti.get 0) 0, max ((B 1).val + v2.val * ti.get 1) 0,
    max ((B 2).val + v2.val * ti.get 2) 0, max ((B 3).val + v2.val * ti.get 3) 0].getD i 0) tro m

theorem bif_le (b : Bool) : (bif b then 1 else 0) ≤ 1 := by cases b <;> simp

theorem bif_eq_one (b : Bool) (h : (bif b then 1 else 0) = 1) : b = true := by
  cases b <;> simp_all

theorem cell_spec {B : Nat → Q} {v2 : Q} {lab : Nat} {env : Env} {c c' : Cost} {n : Nat} {ti tro : Tensor ℚ}
    (hi : List.lookup "input" env.weights = some ti) (hni : ti.data.size = 4)
    (ho : List.lookup "readout" env.weights = some tro) (hno : tro.data.size = 12)
    (h : (cell Interp.counting B v2 lab).run env c = some (n, c')) :
    n ≤ 1 ∧ (n = 1 → lab < 3 ∧ ∀ m, m < 3 → m ≠ lab → Lc B v2 ti tro m < Lc B v2 ti tro lab) := by
  rcases lab with _ | _ | _ | lab
  all_goals
    simp only [cell, Interp.counting_bind, CostM.run_bind, Interp.counting_pure, CostM.run_pure,
      unit_run (j := 0) _ hi (by omega), unit_run (j := 1) _ hi (by omega),
      unit_run (j := 2) _ hi (by omega), unit_run (j := 3) _ hi (by omega),
      dot_run (j := 0) _ ho (by omega), dot_run (j := 1) _ ho (by omega),
      dot_run (j := 2) _ ho (by omega), Interp.counting_lt, CostM.qlt, Interp.counting_band_run,
      Interp.counting_countB, Interp.counting_nzero, getD4Q, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hn, -⟩ := h
    subst hn
  · refine ⟨bif_le _, fun h1 => ?_⟩
    have hb := bif_eq_one _ h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨by omega, fun m hm hm0 => ?_⟩
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · exact hb.1
    · exact hb.2
  · refine ⟨bif_le _, fun h1 => ?_⟩
    have hb := bif_eq_one _ h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨by omega, fun m hm hm0 => ?_⟩
    rcases (show m = 0 ∨ m = 2 by omega) with rfl | rfl
    · exact hb.1
    · exact hb.2
  · refine ⟨bif_le _, fun h1 => ?_⟩
    have hb := bif_eq_one _ h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨by omega, fun m hm hm0 => ?_⟩
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact hb.1
    · exact hb.2
  · exact ⟨by omega, by omega⟩

/-! ## Casts to the real closed form -/

theorem getD_map (a : Array ℚ) (j : Nat) :
    (a.map (fun q : ℚ => (q : ℝ))).getD j 0 = ((a.getD j 0 : ℚ) : ℝ) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[j]? <;> simp

theorem h1_cast (ti : Tensor ℚ) (v0 : ℚ) (j : Nat) :
    ((h1q ti v0 j : ℚ) : ℝ) = H1 (ti.data.map (fun q : ℚ => (q : ℝ))) (v0 : ℝ) j := by
  simp only [h1q, H1, Tensor.get, getD_map]
  push_cast
  rw [zero_add]

theorem h2_cast (ti tr : Tensor ℚ) (v0 v1 : ℚ) (j : Nat) :
    ((h2q ti tr v0 v1 j : ℚ) : ℝ) =
      H2 (ti.data.map (fun q : ℚ => (q : ℝ))) (tr.data.map (fun q : ℚ => (q : ℝ))) (v0 : ℝ) (v1 : ℝ) j := by
  simp only [h2q, H2, dotq, dot4, hl4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tensor.get,
    getD_map]
  push_cast
  rw [h1_cast, h1_cast, h1_cast, h1_cast]
  congr 1
  ring

theorem h3_cast (ti tr : Tensor ℚ) (v0 v1 v2 : ℚ) (j : Nat) :
    ((h3q ti tr v0 v1 v2 j : ℚ) : ℝ) =
      H3 (ti.data.map (fun q : ℚ => (q : ℝ))) (tr.data.map (fun q : ℚ => (q : ℝ))) (v0 : ℝ) (v1 : ℝ) (v2 : ℝ) j := by
  simp only [h3q, Bq, H3, dotq, dot4, hl4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tensor.get,
    getD_map]
  push_cast
  rw [h2_cast, h2_cast, h2_cast, h2_cast]
  congr 1
  ring

theorem L_cast (ti tr tro : Tensor ℚ) (v0 v1 v2 : ℚ) (m : Nat) :
    ((Lq ti tr tro v0 v1 v2 m : ℚ) : ℝ) =
      Lg (ti.data.map (fun q : ℚ => (q : ℝ))) (tr.data.map (fun q : ℚ => (q : ℝ)))
        (tro.data.map (fun q : ℚ => (q : ℝ))) (v0 : ℝ) (v1 : ℝ) (v2 : ℝ) m := by
  simp only [Lq, Lg, dotq, dot4, hl4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tensor.get,
    getD_map]
  push_cast
  rw [h3_cast, h3_cast, h3_cast, h3_cast]
  ring

theorem Lc_eq_Lq {B : Nat → Q} {v2 : Q} {ti tr tro : Tensor ℚ} {v0 v1 : ℚ}
    (hB : ∀ j, j < 4 → (B j).val = Bq ti tr v0 v1 j) (m : Nat) :
    Lc B v2 ti tro m = Lq ti tr tro v0 v1 v2.val m := by
  simp only [Lc, Lq, dotq, h3q, List.getD_cons_zero, List.getD_cons_succ, hB 0 (by omega), hB 1 (by omega),
    hB 2 (by omega), hB 3 (by omega)]

/-! ## From the rational test to `Correct` -/

theorem correct_of (w : Weights ℚ) (tv ti tr tro : Tensor ℚ)
    (hv : List.lookup "values" w = some tv) (hsv : tv.shape = [1024, 1]) (hnv : tv.data.size = 1024)
    (hi : List.lookup "input" w = some ti) (hsi : ti.shape = [4]) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" w = some tr) (hsr : tr.shape = [4, 4]) (hnr : tr.data.size = 16)
    (ho : List.lookup "readout" w = some tro) (hso : tro.shape = [3, 4]) (hno : tro.data.size = 12)
    (k0 k1 k2 : Nat) (h0 : k0 < 1024) (h1 : k1 < 1024) (h2 : k2 < 1024) (lab : Nat)
    (hlab : task.label [k0, k1, k2] = lab) (hl3 : lab < 3)
    (hL : ∀ m, m < 3 → m ≠ lab → Lq ti tr tro (tv.get k0) (tv.get k1) (tv.get k2) m <
      Lq ti tr tro (tv.get k0) (tv.get k1) (tv.get k2) lab) :
    Correct graph w task [k0, k1, k2] := by
  have hv' : List.lookup "values" (realWeights w) = some ⟨[1024, 1], tv.data.map (fun q : ℚ => (q : ℝ))⟩ := by
    rw [lookup_realWeights, hv, Option.map_some, Tensor.map, hsv]
  have hi' : List.lookup "input" (realWeights w) = some ⟨[4], ti.data.map (fun q : ℚ => (q : ℝ))⟩ := by
    rw [lookup_realWeights, hi, Option.map_some, Tensor.map, hsi]
  have hr' : List.lookup "recurrent" (realWeights w) = some ⟨[4, 4], tr.data.map (fun q : ℚ => (q : ℝ))⟩ := by
    rw [lookup_realWeights, hr, Option.map_some, Tensor.map, hsr]
  have ho' : List.lookup "readout" (realWeights w) = some ⟨[3, 4], tro.data.map (fun q : ℚ => (q : ℝ))⟩ := by
    rw [lookup_realWeights, ho, Option.map_some, Tensor.map, hso]
  have hsem := sem_closed (realWeights w) _ _ _ _ hv' (by simp [hnv]) hi' (by simp [hni]) hr' (by simp [hnr])
    ho' (by simp [hno]) k0 k1 k2 h0 h1 h2
  have hval : ∀ k, (tv.data.map (fun q : ℚ => (q : ℝ)))[k]?.getD 0 = ((tv.get k : ℚ) : ℝ) := by
    intro k
    rw [← Array.getD_eq_getD_getElem?, getD_map, Tensor.get]
  simp only [hval] at hsem
  have key : ∀ m, m < 3 → (outT (ti.data.map (fun q : ℚ => (q : ℝ))) (tr.data.map (fun q : ℚ => (q : ℝ)))
      (tro.data.map (fun q : ℚ => (q : ℝ))) ((tv.get k0 : ℚ) : ℝ) ((tv.get k1 : ℚ) : ℝ) ((tv.get k2 : ℚ) : ℝ)).get m =
      ((Lq ti tr tro (tv.get k0) (tv.get k1) (tv.get k2) m : ℚ) : ℝ) := by
    intro m hm
    rw [L_cast]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> rfl
  refine ⟨_, hsem, rfl, ?_, ?_⟩
  · show task.label [k0, k1, k2] < 3
    omega
  · intro j hj hjl
    rw [hlab] at hjl ⊢
    rw [key j hj, key lab hl3]
    exact_mod_cast hL j hj hjl

/-! ## The loops -/

section loops

open Classical

variable {env : Env} {tv ti tr tro : Tensor ℚ}
    (hv : List.lookup "values" env.weights = some tv) (hsv : tv.shape = [1024, 1]) (hnv : tv.data.size = 1024)
    (hi : List.lookup "input" env.weights = some ti) (hsi : ti.shape = [4]) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" env.weights = some tr) (hsr : tr.shape = [4, 4]) (hnr : tr.data.size = 16)
    (ho : List.lookup "readout" env.weights = some tro) (hso : tro.shape = [3, 4]) (hno : tro.data.size = 12)

include hv hsv hnv hi hsi hni hr hsr hnr ho hso hno

theorem loopK2_spec {B : Nat → Q} {k0 k1 : Nat} (h0 : k0 < 1024) (h1 : k1 < 1024)
    (hB : ∀ j, j < 4 → (B j).val = Bq ti tr (tv.get k0) (tv.get k1) j) :
    ∀ (n : Nat), n ≤ 1024 → ∀ (c c' : Cost) (m : Nat),
      (loopK2 Interp.counting B k0 k1 n).run env c = some (m, c') →
      m ≤ ((((List.range n).flatMap fun k2 => [[]].map (k2 :: ·)).map (k1 :: ·)).map (k0 :: ·)).countP
        fun x => decide (Correct graph env.weights task x)
  | 0, _, c, c', m, h => by
    simp only [loopK2, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | n + 1, hn, c, c', m, h => by
    simp only [loopK2, Interp.counting_bind, CostM.run_bind] at h
    split at h
    · rename_i v2 c1 hv2
      obtain ⟨hv2v, rfl⟩ := CostM.weight_run_get hv hv2
      split at h
      · rename_i m1 c2 hc
        split at h
        · rename_i m2 c3 hrec
          simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nadd, Nat.add_eq, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have ih := loopK2_spec h0 h1 hB n (by omega) c2 c3 m2 hrec
          have hcell := cell_spec hi hni ho hno hc
          rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.flatMap_append,
            List.map_append, List.map_append, List.countP_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
            List.countP_cons, List.countP_nil] at ih ⊢
          rcases Nat.lt_or_ge m1 1 with hm | hm
          · omega
          · have hm1 : m1 = 1 := by omega
            obtain ⟨hl3, hL⟩ := hcell.2 hm1
            have hcor : Correct graph env.weights task [k0, k1, n] := by
              apply correct_of env.weights tv ti tr tro hv hsv hnv hi hsi hni hr hsr hnr ho hso hno k0 k1 n h0 h1
                (by omega) _ rfl hl3
              intro m' hm' hml
              have := hL m' hm' hml
              rwa [Lc_eq_Lq hB, Lc_eq_Lq hB, hv2v] at this
            simp only [hcor, decide_true, ↓reduceIte]
            omega
        · cases h
      · cases h
    · cases h

theorem loopK1_spec {v0 : Q} {k0 : Nat} (h0 : k0 < 1024) (hv0 : v0.val = tv.get k0) :
    ∀ (n : Nat), n ≤ 1024 → ∀ (c c' : Cost) (m : Nat),
      (loopK1 Interp.counting v0 k0 n).run env c = some (m, c') →
      m ≤ (((List.range n).flatMap fun k1 =>
        (((List.range 1024).flatMap fun k2 => [[]].map (k2 :: ·)).map (k1 :: ·))).map (k0 :: ·)).countP
        fun x => decide (Correct graph env.weights task x)
  | 0, _, c, c', m, h => by
    simp only [loopK1, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | n + 1, hn, c, c', m, h => by
    simp only [loopK1, Interp.counting_bind, CostM.run_bind] at h
    split at h
    · rename_i v1 c1 hv1
      obtain ⟨hv1v, rfl⟩ := CostM.weight_run_get hv hv1
      split at h
      · rename_i B c2 hpb
        split at h
        · rename_i m1 c3 hk2
          split at h
          · rename_i m2 c4 hrec
            simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nadd, Nat.add_eq, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have ih := loopK1_spec h0 hv0 n (by omega) c3 c4 m2 hrec
            have hB := pairB_spec hi hni hr hnr hpb
            rw [hv0, hv1v] at hB
            have h2 := loopK2_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno h0 (by omega) hB 1024 le_rfl
              c2 c3 m1 hk2
            rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.flatMap_append,
              List.map_append, List.countP_append]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil] at ih h2 ⊢
            omega
          · cases h
        · cases h
      · cases h
    · cases h

theorem loopK0_spec (a len : Nat) :
    ∀ (n : Nat), n ≤ 1024 → ∀ (c c' : Cost) (m : Nat),
      (loopK0 Interp.counting a len n).run env c = some (m, c') →
      m ≤ ((List.range n).flatMap fun k0 => ((List.range 1024).flatMap fun k1 =>
        (((List.range 1024).flatMap fun k2 => [[]].map (k2 :: ·)).map (k1 :: ·))).map (k0 :: ·)).countP
        fun x => decide (Correct graph env.weights task x)
  | 0, _, c, c', m, h => by
    simp only [loopK0, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | n + 1, hn, c, c', m, h => by
    simp only [loopK0, Interp.counting_bind, CostM.run_bind] at h
    rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.flatMap_append,
      List.countP_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split at h
    · rename_i m1 c1 hm1
      split at h
      · rename_i m2 c2 hrec
        simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nadd, Nat.add_eq, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have ih := loopK0_spec a len n (by omega) c1 c2 m2 hrec
        simp only [List.map_cons, List.map_nil] at ih ⊢
        split at hm1
        · simp only [Interp.counting_bind, CostM.run_bind] at hm1
          split at hm1
          · rename_i v0 c0 hv0
            obtain ⟨hv0v, rfl⟩ := CostM.weight_run_get hv hv0
            have h1 := loopK1_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno (by omega) hv0v 1024 le_rfl
              _ _ m1 hm1
            simp only [List.map_cons, List.map_nil] at h1
            omega
          · cases hm1
        · simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nzero, Option.some.injEq,
            Prod.mk.injEq] at hm1
          omega
      · cases h
    · cases h

end loops

theorem allInputs_eq : allInputs task.space = (List.range 1024).flatMap fun k0 => ((List.range 1024).flatMap fun k1 =>
        (((List.range 1024).flatMap fun k2 => [[]].map (k2 :: ·)).map (k1 :: ·))).map (k0 :: ·) := by
  show allInputs [1024, 1024, 1024] = _
  simp only [allInputs]

theorem D_sound (plan : List Nat) : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    CostM.exec (D plan Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task := by
  intro w c n cost h
  rw [CostM.exec, D] at h
  simp only [Interp.counting_bind, Interp.counting_pure, Interp.counting_weightShape,
    Interp.counting_weightSize, CostM.run_bind, CostM.weightShape, CostM.weightSize] at h
  rcases hlv : List.lookup "values" w with _ | tv <;> simp only [hlv] at h
  · cases h
  rcases hli : List.lookup "input" w with _ | ti <;> simp only [hli] at h
  · cases h
  rcases hlr : List.lookup "recurrent" w with _ | tr <;> simp only [hlr] at h
  · cases h
  rcases hlo : List.lookup "readout" w with _ | tro <;> simp only [hlo] at h
  · cases h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨hsv, hsi⟩, hsr⟩, hso⟩, hnv⟩, hni⟩, hnr⟩, hno⟩ := hcond
    unfold numCorrect
    rw [allInputs_eq]
    exact loopK0_spec (env := ⟨w, c⟩) hlv hsv hnv hli hsi hni hlr hsr hnr hlo hso hno _ _ 1024 le_rfl [] cost n h
  · exact absurd h (by
      show ¬ (CostM.fail.run ⟨w, c⟩ [] = some (n, cost))
      simp [CostM.fail])

end Candidate.Cell
