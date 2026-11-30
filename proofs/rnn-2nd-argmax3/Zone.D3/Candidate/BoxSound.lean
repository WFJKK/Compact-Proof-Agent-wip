import Candidate.BoxCorrect

namespace Candidate.Box

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Cell Candidate.BoxMath

/-! ## Values monotone -/

theorem monoLoop_spec {env : Env} {tv : Tensor ℚ} (hv : List.lookup "values" env.weights = some tv) :
    ∀ (n : Nat) (c c' : Cost), (monoLoop Interp.counting n).run env c = some (true, c') →
      ∀ k, k < n → tv.get k < tv.get (k + 1)
  | 0, c, c', h => fun k hk => by omega
  | n + 1, c, c', h => by
    simp only [monoLoop, Interp.counting_bind] at h
    obtain ⟨a, k, ha, h⟩ := bind_some h
    obtain ⟨hav, -⟩ := CostM.weight_run_get hv ha
    obtain ⟨b, k, hb, h⟩ := bind_some h
    obtain ⟨hbv, -⟩ := CostM.weight_run_get hv hb
    obtain ⟨t, k, ht, h⟩ := bind_some h
    obtain ⟨r, k, hr, h⟩ := bind_some h
    rw [Interp.counting_band_run] at h
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    simp only [Interp.counting_lt, CostM.qlt, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at ht
    have ih := monoLoop_spec hv n _ _ hr
    intro k hk
    rcases Nat.lt_or_ge k n with hkn | hkn
    · exact ih k hkn
    · have : k = n := by omega
      subst this
      rw [← hav, ← hbv]
      exact ht.1

theorem mono_le {tv : Tensor ℚ} (hm : ∀ k, k < 1023 → tv.get k < tv.get (k + 1)) :
    ∀ (d i : Nat), i + d ≤ 1023 → tv.get i ≤ tv.get (i + d)
  | 0, i, _ => le_rfl
  | d + 1, i, h => by
    have := mono_le hm d i (by omega)
    have h2 := hm (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega]
    exact le_trans this (le_of_lt h2)

theorem mono_le' {tv : Tensor ℚ} (hm : ∀ k, k < 1023 → tv.get k < tv.get (k + 1)) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ 1023) : tv.get i ≤ tv.get j := by
  have := mono_le hm (j - i) i (by omega)
  rwa [show i + (j - i) = j by omega] at this

theorem dsum_congr_c {c c' h : Nat → ℚ} (hc : ∀ j, j < 4 → c j = c' j) :
    BoxMath.dsum c h = BoxMath.dsum c' h := by
  simp only [BoxMath.dsum, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]

/-! ## A passed box is correct everywhere -/

theorem boxBit_spec {env : Env} {tv ti tr tro : Tensor ℚ}
    (hv : List.lookup "values" env.weights = some tv) (hsv : tv.shape = [1024, 1]) (hnv : tv.data.size = 1024)
    (hi : List.lookup "input" env.weights = some ti) (hsi : ti.shape = [4]) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" env.weights = some tr) (hsr : tr.shape = [4, 4]) (hnr : tr.data.size = 16)
    (ho : List.lookup "readout" env.weights = some tro) (hso : tro.shape = [3, 4]) (hno : tro.data.size = 12)
    (hm : ∀ k, k < 1023 → tv.get k < tv.get (k + 1))
    {a0 a1 a2 s : Nat} (hs : 1 ≤ s) (h0 : a0 + s ≤ 1024) (h1 : a1 + s ≤ 1024) (h2 : a2 + s ≤ 1024)
    {c c' : Cost} (h : (boxBit Interp.counting a0 a1 a2 s).run env c = some (true, c')) :
    ∀ k0 k1 k2, a0 ≤ k0 → k0 < a0 + s → a1 ≤ k1 → k1 < a1 + s → a2 ≤ k2 → k2 < a2 + s →
      Correct graph env.weights task [k0, k1, k2] := by
  unfold boxBit at h
  split at h
  · simp [Interp.counting_pure, CostM.run_pure] at h
  · rename_i lab m1 m2 hch
    simp only [Interp.counting_bind] at h
    obtain ⟨l0, k, hl0, h⟩ := bind_some h
    obtain ⟨hl0v, -⟩ := CostM.weight_run_get hv hl0
    obtain ⟨u0, k, hu0, h⟩ := bind_some h
    obtain ⟨hu0v, -⟩ := CostM.weight_run_get hv hu0
    obtain ⟨l1, k, hl1, h⟩ := bind_some h
    obtain ⟨hl1v, -⟩ := CostM.weight_run_get hv hl1
    obtain ⟨u1, k, hu1, h⟩ := bind_some h
    obtain ⟨hu1v, -⟩ := CostM.weight_run_get hv hu1
    obtain ⟨l2, k, hl2, h⟩ := bind_some h
    obtain ⟨hl2v, -⟩ := CostM.weight_run_get hv hl2
    obtain ⟨u2, k, hu2, h⟩ := bind_some h
    obtain ⟨hu2v, -⟩ := CostM.weight_run_get hv hu2
    obtain ⟨hlab, hm1, hm2, hother, hlabel⟩ := chamber_spec hch
    obtain ⟨c1, k, hc1, h⟩ := bind_some h
    have C1 := cvec_spec ho hno hlab hm1 hc1
    obtain ⟨c2, k, hc2, h⟩ := bind_some h
    have C2 := cvec_spec ho hno hlab hm2 hc2
    obtain ⟨S1, S2, S3, D1, D2⟩ := boxTest_spec hi hni hr hnr h
    have bl0 : l0.val ≤ u0.val := by rw [hl0v, hu0v]; exact mono_le' hm (by omega) (by omega)
    have bl1 : l1.val ≤ u1.val := by rw [hl1v, hu1v]; exact mono_le' hm (by omega) (by omega)
    have bl2 : l2.val ≤ u2.val := by rw [hl2v, hu2v]; exact mono_le' hm (by omega) (by omega)
    intro k0 k1 k2 a0k k0a a1k k1a a2k k2a
    have B1 := box_main bl0 bl1 bl2 ti tr S1 S2 S3 _ D1 (tv.get k0) (tv.get k1) (tv.get k2)
      (by rw [hl0v]; exact mono_le' hm (by omega) (by omega)) (by rw [hu0v]; exact mono_le' hm (by omega) (by omega))
      (by rw [hl1v]; exact mono_le' hm (by omega) (by omega)) (by rw [hu1v]; exact mono_le' hm (by omega) (by omega))
      (by rw [hl2v]; exact mono_le' hm (by omega) (by omega)) (by rw [hu2v]; exact mono_le' hm (by omega) (by omega))
    have B2 := box_main bl0 bl1 bl2 ti tr S1 S2 S3 _ D2 (tv.get k0) (tv.get k1) (tv.get k2)
      (by rw [hl0v]; exact mono_le' hm (by omega) (by omega)) (by rw [hu0v]; exact mono_le' hm (by omega) (by omega))
      (by rw [hl1v]; exact mono_le' hm (by omega) (by omega)) (by rw [hu1v]; exact mono_le' hm (by omega) (by omega))
      (by rw [hl2v]; exact mono_le' hm (by omega) (by omega)) (by rw [hu2v]; exact mono_le' hm (by omega) (by omega))
    rw [dsum_congr_c C1, ← Lq_sub] at B1
    rw [dsum_congr_c C2, ← Lq_sub] at B2
    apply correct_of env.weights tv ti tr tro hv hsv hnv hi hsi hni hr hsr hnr ho hso hno k0 k1 k2 (by omega)
      (by omega) (by omega) lab (hlabel k0 k1 k2 a0k k0a a1k k1a a2k k2a) hlab
    intro m hm3 hml
    rcases hother m hm3 hml with rfl | rfl
    · linarith
    · linarith

/-! ## Counting over boxes -/

/-- the cells of the box, in the order of `allInputs` -/
def cells (a0 a1 a2 s : Nat) : List Input :=
  (List.range' a0 s).flatMap fun k0 => ((List.range' a1 s).flatMap fun k1 =>
    (((List.range' a2 s).flatMap fun k2 => [[]].map (k2 :: ·)).map (k1 :: ·))).map (k0 :: ·)

def cnt (q : Nat → Nat → Nat → Nat) (a0 a1 a2 s : Nat) : Nat :=
  ((List.range' a0 s).map fun k0 => ((List.range' a1 s).map fun k1 =>
    ((List.range' a2 s).map fun k2 => q k0 k1 k2).sum).sum).sum

theorem countP_cells (p : Input → Bool) (a0 a1 a2 s : Nat) :
    (cells a0 a1 a2 s).countP p = cnt (fun k0 k1 k2 => if p [k0, k1, k2] then 1 else 0) a0 a1 a2 s := by
  simp [cells, cnt, List.countP_flatMap, List.countP_map, List.countP_cons, Function.comp_def]

theorem range'_split (a h : Nat) : List.range' a (h + h) = List.range' a h ++ List.range' (a + h) h := by
  rw [List.range'_append_1]

theorem cnt_split (q : Nat → Nat → Nat → Nat) (a0 a1 a2 h : Nat) :
    cnt q a0 a1 a2 (h + h) = cnt q a0 a1 a2 h + cnt q a0 a1 (a2 + h) h + cnt q a0 (a1 + h) a2 h +
      cnt q a0 (a1 + h) (a2 + h) h + cnt q (a0 + h) a1 a2 h + cnt q (a0 + h) a1 (a2 + h) h +
      cnt q (a0 + h) (a1 + h) a2 h + cnt q (a0 + h) (a1 + h) (a2 + h) h := by
  simp only [cnt, range'_split, List.map_append, List.sum_append, List.sum_map_add]
  omega

theorem sum_map_const (l : List Nat) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

theorem cnt_full (q : Nat → Nat → Nat → Nat) (a0 a1 a2 s : Nat)
    (hq : ∀ k0 k1 k2, a0 ≤ k0 → k0 < a0 + s → a1 ≤ k1 → k1 < a1 + s → a2 ≤ k2 → k2 < a2 + s → q k0 k1 k2 = 1) :
    cnt q a0 a1 a2 s = s * s * s := by
  simp only [cnt]
  have inner : ∀ k0 ∈ List.range' a0 s,
      ((List.range' a1 s).map fun k1 => ((List.range' a2 s).map fun k2 => q k0 k1 k2).sum).sum = s * s := by
    intro k0 hk0
    rw [List.mem_range'_1] at hk0
    have inner2 : ∀ k1 ∈ List.range' a1 s, ((List.range' a2 s).map fun k2 => q k0 k1 k2).sum = s := by
      intro k1 hk1
      rw [List.mem_range'_1] at hk1
      have e : (List.range' a2 s).map (fun k2 => q k0 k1 k2) = (List.range' a2 s).map (fun _ => 1) :=
        List.map_congr_left (fun k2 hk2 => by
          rw [List.mem_range'_1] at hk2
          exact hq k0 k1 k2 hk0.1 hk0.2 hk1.1 hk1.2 hk2.1 hk2.2)
      rw [e, sum_map_const, List.length_range', Nat.mul_one]
    have e : (List.range' a1 s).map (fun k1 => ((List.range' a2 s).map fun k2 => q k0 k1 k2).sum) =
        (List.range' a1 s).map (fun _ => s) := List.map_congr_left inner2
    rw [e, sum_map_const, List.length_range']
  have e : (List.range' a0 s).map (fun k0 => ((List.range' a1 s).map fun k1 =>
      ((List.range' a2 s).map fun k2 => q k0 k1 k2).sum).sum) = (List.range' a0 s).map (fun _ => s * s) :=
    List.map_congr_left inner
  rw [e, sum_map_const, List.length_range']
  ring

end Candidate.Box
