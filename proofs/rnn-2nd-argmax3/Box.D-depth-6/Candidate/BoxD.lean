import Candidate.BoxSound

namespace Candidate.Box

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Cell Candidate.BoxMath

theorem octree_zero {env : Env} : ∀ (d s a0 a1 a2 : Nat) (c c' : Cost) (n : Nat),
    (octree Interp.counting d false s a0 a1 a2).run env c = some (n, c') → n = 0
  | 0, s, a0, a1, a2, c, c', n, h => by
    simp only [octree, Interp.counting_bind] at h
    obtain ⟨ok, k, hok, h⟩ := bind_some h
    obtain ⟨b, k, hb, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hb
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_false] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nscale, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | d + 1, s, a0, a1, a2, c, c', n, h => by
    simp only [octree, Interp.counting_bind] at h
    obtain ⟨ok, k, hok, h⟩ := bind_some h
    obtain ⟨b, k, hb, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hb
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_false] at hb
    obtain ⟨rfl, -⟩ := hb
    obtain ⟨nb, k, hnb, h⟩ := bind_some h
    obtain ⟨pf', k, hpf, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hpf
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_false] at hpf
    obtain ⟨rfl, -⟩ := hpf
    obtain ⟨n0, k, h0, h⟩ := bind_some h
    obtain ⟨n1, k, h1, h⟩ := bind_some h
    obtain ⟨n2, k, h2, h⟩ := bind_some h
    obtain ⟨n3, k, h3, h⟩ := bind_some h
    obtain ⟨n4, k, h4, h⟩ := bind_some h
    obtain ⟨n5, k, h5, h⟩ := bind_some h
    obtain ⟨n6, k, h6, h⟩ := bind_some h
    obtain ⟨n7, k, h7, h⟩ := bind_some h
    simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nscale, Interp.counting_nadd,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [octree_zero d _ _ _ _ _ _ _ h0, octree_zero d _ _ _ _ _ _ _ h1, octree_zero d _ _ _ _ _ _ _ h2,
      octree_zero d _ _ _ _ _ _ _ h3, octree_zero d _ _ _ _ _ _ _ h4, octree_zero d _ _ _ _ _ _ _ h5,
      octree_zero d _ _ _ _ _ _ _ h6, octree_zero d _ _ _ _ _ _ _ h7]
    rfl

section spec

open Classical

variable {env : Env} {tv ti tr tro : Tensor ℚ}
    (hv : List.lookup "values" env.weights = some tv) (hsv : tv.shape = [1024, 1]) (hnv : tv.data.size = 1024)
    (hi : List.lookup "input" env.weights = some ti) (hsi : ti.shape = [4]) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" env.weights = some tr) (hsr : tr.shape = [4, 4]) (hnr : tr.data.size = 16)
    (ho : List.lookup "readout" env.weights = some tro) (hso : tro.shape = [3, 4]) (hno : tro.data.size = 12)
    (hm : ∀ k, k < 1023 → tv.get k < tv.get (k + 1))

include hv hsv hnv hi hsi hni hr hsr hnr ho hso hno hm

theorem octree_spec : ∀ (d : Nat) (pf : Bool) (s a0 a1 a2 e : Nat), s = e * 2 ^ d → 1 ≤ e →
    a0 + s ≤ 1024 → a1 + s ≤ 1024 → a2 + s ≤ 1024 → ∀ (c c' : Cost) (n : Nat),
    (octree Interp.counting d pf s a0 a1 a2).run env c = some (n, c') →
    n ≤ (cells a0 a1 a2 s).countP fun x => decide (Correct graph env.weights task x)
  | 0, pf, s, a0, a1, a2, e, hs, he, b0, b1, b2, c, c', n, h => by
    simp only [octree, Interp.counting_bind] at h
    obtain ⟨ok, k, hok, h⟩ := bind_some h
    obtain ⟨b, k, hb, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nscale, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases hop : (ok && pf) with
    | false => simp
    | true =>
      simp only [Bool.and_eq_true] at hop
      obtain ⟨rfl, -⟩ := hop
      have hs1 : 1 ≤ s := by rw [hs]; simp; omega
      have all := boxBit_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno hm hs1 b0 b1 b2 hok
      rw [countP_cells, cnt_full]
      · simp
      · intro k0 k1 k2 a b c d e f
        simp [all k0 k1 k2 a b c d e f]
  | d + 1, pf, s, a0, a1, a2, e, hs, he, b0, b1, b2, c, c', n, h => by
    simp only [octree, Interp.counting_bind] at h
    obtain ⟨ok, k, hok, h⟩ := bind_some h
    obtain ⟨b, k, hb, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    obtain ⟨nb, k, hnb, h⟩ := bind_some h
    rw [Interp.counting_bnot_run] at hnb
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb
    obtain ⟨rfl, -⟩ := hnb
    obtain ⟨pf', k, hpf, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hpf
    simp only [Option.some.injEq, Prod.mk.injEq] at hpf
    obtain ⟨rfl, -⟩ := hpf
    obtain ⟨n0, k, h0, h⟩ := bind_some h
    obtain ⟨n1, k, h1, h⟩ := bind_some h
    obtain ⟨n2, k, h2, h⟩ := bind_some h
    obtain ⟨n3, k, h3, h⟩ := bind_some h
    obtain ⟨n4, k, h4, h⟩ := bind_some h
    obtain ⟨n5, k, h5, h⟩ := bind_some h
    obtain ⟨n6, k, h6, h⟩ := bind_some h
    obtain ⟨n7, k, h7, h⟩ := bind_some h
    simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nscale, Interp.counting_nadd,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hs2 : s = 2 * (e * 2 ^ d) := by rw [hs, Nat.pow_succ]; ring
    have hh : s / 2 = e * 2 ^ d := by rw [hs2, Nat.mul_div_cancel_left _ (by norm_num)]
    have hhh : s / 2 + s / 2 = s := by omega
    cases hop : (ok && pf) with
    | true =>
      simp only [Bool.and_eq_true] at hop
      obtain ⟨rfl, rfl⟩ := hop
      try simp only [Bool.not_true, Bool.false_and] at h0 h1 h2 h3 h4 h5 h6 h7
      rw [octree_zero d _ _ _ _ _ _ _ h0, octree_zero d _ _ _ _ _ _ _ h1, octree_zero d _ _ _ _ _ _ _ h2,
        octree_zero d _ _ _ _ _ _ _ h3, octree_zero d _ _ _ _ _ _ _ h4, octree_zero d _ _ _ _ _ _ _ h5,
        octree_zero d _ _ _ _ _ _ _ h6, octree_zero d _ _ _ _ _ _ _ h7]
      have hs1 : 1 ≤ s := by rw [hs]; exact Nat.mul_pos he (Nat.pow_pos (by norm_num))
      have all := boxBit_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno hm hs1 b0 b1 b2 hok
      rw [countP_cells, cnt_full]
      · simp
      · intro k0 k1 k2 a b c d e f
        simp [all k0 k1 k2 a b c d e f]
    | false =>
      rw [Bool.cond_false]
      show 0 + (n0 + (n1 + (n2 + (n3 + (n4 + (n5 + (n6 + n7))))))) ≤ _
      have i0 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h0
      have i1 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h1
      have i2 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h2
      have i3 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h3
      have i4 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h4
      have i5 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h5
      have i6 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h6
      have i7 := octree_spec d _ _ _ _ _ e hh he (by omega) (by omega) (by omega) _ _ _ h7
      rw [countP_cells] at i0 i1 i2 i3 i4 i5 i6 i7 ⊢
      rw [← hhh, cnt_split]
      omega

end spec

theorem allInputs_cells : allInputs task.space = cells 0 0 0 1024 := by
  rw [allInputs_eq, cells, List.range_eq_range']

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
    rw [allInputs_cells]
    obtain ⟨mono, k, hmono, h⟩ := bind_some h
    cases mono with
    | false =>
      rw [octree_zero (env := ⟨w, c⟩) _ _ _ _ _ _ _ _ h]
      exact Nat.zero_le _
    | true =>
      have hm := monoLoop_spec (env := ⟨w, c⟩) hlv 1023 _ _ hmono
      have hd : min (plan.getD 0 0) 10 ≤ 10 := Nat.min_le_right _ _
      have hdiv : 2 ^ (min (plan.getD 0 0) 10) ∣ 1024 := by
        rw [show (1024 : Nat) = 2 ^ 10 by norm_num]
        exact Nat.pow_dvd_pow 2 hd
      have he : 1 ≤ 1024 / 2 ^ (min (plan.getD 0 0) 10) := by
        rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
        rw [one_mul]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hd) (by norm_num)
      exact octree_spec (env := ⟨w, c⟩) hlv hsv hnv hli hsi hni hlr hsr hnr hlo hso hno hm _ true 1024 0 0 0
        (1024 / 2 ^ (min (plan.getD 0 0) 10)) (Nat.div_mul_cancel hdiv).symm he (by omega) (by omega) (by omega)
        _ _ _ h
  · exact absurd h (by
      show ¬ (CostM.fail.run ⟨w, c⟩ [] = some (n, cost))
      simp [CostM.fail])

end Candidate.Box
