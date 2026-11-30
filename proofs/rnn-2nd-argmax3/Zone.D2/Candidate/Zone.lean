import Candidate.BoxD

namespace Candidate.Zone

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Cell Candidate.BoxMath Candidate.Box

/-! ## A zoned octree: a box splits only where the plan says (mask of 64-blocks, tie-plane band at 16) -/

def dist (i j : Nat) : Nat := (i - j) + (j - i)

/-- whether the box `[a0,a0+s) × ...` splits: sides ≥ 128 always; 64 and 32 iff the mask bit of their
    64-block is set; 16 iff moreover the 16-block is within `w` of a tie plane; smaller never -/
def zone (mask : List Nat) (w : Nat) (a0 a1 a2 s : Nat) : Bool :=
  if 128 ≤ s then true
  else if 32 ≤ s then mask.getD ((a0 / 64) * 256 + (a1 / 64) * 16 + a2 / 64) 0 != 0
  else if s = 16 then
    (mask.getD ((a0 / 64) * 256 + (a1 / 64) * 16 + a2 / 64) 0 != 0) &&
    (decide (dist (a0 / 16) (a1 / 16) ≤ w) || decide (dist (a1 / 16) (a2 / 16) ≤ w) ||
      decide (dist (a0 / 16) (a2 / 16) ≤ w))
  else false

/-- The zoned octree: a box is counted when it passes and no ancestor did; it splits (into 8 halves, with
    `pf' = ¬ok ∧ pf`) only when `z` says so and its side is even. -/
def zoct (I : Interp) (z : Nat → Nat → Nat → Nat → Bool) : Nat → I.B → Nat → Nat → Nat → Nat → I.M I.N
  | 0, pf, s, a0, a1, a2 => do
    let ok ← boxBit I a0 a1 a2 s
    let b ← I.band "c" ok pf
    pure (I.nscale (s * s * s) b)
  | d + 1, pf, s, a0, a1, a2 => do
    let ok ← boxBit I a0 a1 a2 s
    let b ← I.band "c" ok pf
    if z a0 a1 a2 s && s % 2 == 0 then
      let nb ← I.bnot "c" ok
      let pf' ← I.band "c" nb pf
      let h := s / 2
      let n0 ← zoct I z d pf' h a0 a1 a2
      let n1 ← zoct I z d pf' h a0 a1 (a2 + h)
      let n2 ← zoct I z d pf' h a0 (a1 + h) a2
      let n3 ← zoct I z d pf' h a0 (a1 + h) (a2 + h)
      let n4 ← zoct I z d pf' h (a0 + h) a1 a2
      let n5 ← zoct I z d pf' h (a0 + h) a1 (a2 + h)
      let n6 ← zoct I z d pf' h (a0 + h) (a1 + h) a2
      let n7 ← zoct I z d pf' h (a0 + h) (a1 + h) (a2 + h)
      pure (I.nadd (I.nscale (s * s * s) b) (I.nadd n0 (I.nadd n1 (I.nadd n2 (I.nadd n3
        (I.nadd n4 (I.nadd n5 (I.nadd n6 n7))))))))
    else
      pure (I.nscale (s * s * s) b)

/-- plan: `[w, mask entries (16³, row-major) ...]` -/
def D2 (plan : List Nat) : Checker := fun I => do
  let sv ← I.weightShape "values"
  let si ← I.weightShape "input"
  let sr ← I.weightShape "recurrent"
  let so ← I.weightShape "readout"
  let nv ← I.weightSize "values"
  let ni ← I.weightSize "input"
  let nr ← I.weightSize "recurrent"
  let no ← I.weightSize "readout"
  if sv == [1024, 1] && si == [4] && sr == [4, 4] && so == [3, 4] && nv == 1024 && ni == 4 &&
      nr == 16 && no == 12 then
    let mono ← monoLoop I 1023
    zoct I (zone (plan.drop 1) (plan.getD 0 0)) 7 mono 1024 0 0 0
  else
    I.fail

theorem zoct_zero {env : Env} (z : Nat → Nat → Nat → Nat → Bool) :
    ∀ (d s a0 a1 a2 : Nat) (c c' : Cost) (n : Nat),
    (zoct Interp.counting z d false s a0 a1 a2).run env c = some (n, c') → n = 0
  | 0, s, a0, a1, a2, c, c', n, h => by
    simp only [zoct, Interp.counting_bind] at h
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
    simp only [zoct, Interp.counting_bind] at h
    obtain ⟨ok, k, hok, h⟩ := bind_some h
    obtain ⟨b, k, hb, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hb
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_false] at hb
    obtain ⟨rfl, -⟩ := hb
    split at h
    · obtain ⟨nb, k, hnb, h⟩ := bind_some h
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
      rw [zoct_zero z d _ _ _ _ _ _ _ h0, zoct_zero z d _ _ _ _ _ _ _ h1, zoct_zero z d _ _ _ _ _ _ _ h2,
        zoct_zero z d _ _ _ _ _ _ _ h3, zoct_zero z d _ _ _ _ _ _ _ h4, zoct_zero z d _ _ _ _ _ _ _ h5,
        zoct_zero z d _ _ _ _ _ _ _ h6, zoct_zero z d _ _ _ _ _ _ _ h7]
      rfl
    · simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nscale, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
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

theorem zoct_spec (z : Nat → Nat → Nat → Nat → Bool) : ∀ (d : Nat) (pf : Bool) (s a0 a1 a2 : Nat), 1 ≤ s →
    a0 + s ≤ 1024 → a1 + s ≤ 1024 → a2 + s ≤ 1024 → ∀ (c c' : Cost) (n : Nat),
    (zoct Interp.counting z d pf s a0 a1 a2).run env c = some (n, c') →
    n ≤ (cells a0 a1 a2 s).countP fun x => decide (Correct graph env.weights task x)
  | 0, pf, s, a0, a1, a2, hs1, b0, b1, b2, c, c', n, h => by
    simp only [zoct, Interp.counting_bind] at h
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
      have all := boxBit_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno hm hs1 b0 b1 b2 hok
      rw [countP_cells, cnt_full]
      · simp
      · intro k0 k1 k2 a b c d e f
        simp [all k0 k1 k2 a b c d e f]
  | d + 1, pf, s, a0, a1, a2, hs1, b0, b1, b2, c, c', n, h => by
    simp only [zoct, Interp.counting_bind] at h
    obtain ⟨ok, k, hok, h⟩ := bind_some h
    obtain ⟨b, k, hb, h⟩ := bind_some h
    rw [Interp.counting_band_run] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    split at h
    · rename_i hz
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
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
      have hhh : s / 2 + s / 2 = s := by omega
      have hh1 : 1 ≤ s / 2 := by omega
      cases hop : (ok && pf) with
      | true =>
        simp only [Bool.and_eq_true] at hop
        obtain ⟨rfl, rfl⟩ := hop
        try simp only [Bool.not_true, Bool.false_and] at h0 h1 h2 h3 h4 h5 h6 h7
        rw [zoct_zero z d _ _ _ _ _ _ _ h0, zoct_zero z d _ _ _ _ _ _ _ h1, zoct_zero z d _ _ _ _ _ _ _ h2,
          zoct_zero z d _ _ _ _ _ _ _ h3, zoct_zero z d _ _ _ _ _ _ _ h4, zoct_zero z d _ _ _ _ _ _ _ h5,
          zoct_zero z d _ _ _ _ _ _ _ h6, zoct_zero z d _ _ _ _ _ _ _ h7]
        have all := boxBit_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno hm hs1 b0 b1 b2 hok
        rw [countP_cells, cnt_full]
        · simp
        · intro k0 k1 k2 a b c d e f
          simp [all k0 k1 k2 a b c d e f]
      | false =>
        rw [Bool.cond_false]
        show 0 + (n0 + (n1 + (n2 + (n3 + (n4 + (n5 + (n6 + n7))))))) ≤ _
        have i0 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h0
        have i1 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h1
        have i2 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h2
        have i3 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h3
        have i4 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h4
        have i5 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h5
        have i6 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h6
        have i7 := zoct_spec z d _ _ _ _ _ hh1 (by omega) (by omega) (by omega) _ _ _ h7
        rw [countP_cells] at i0 i1 i2 i3 i4 i5 i6 i7 ⊢
        rw [← hhh, cnt_split]
        omega
    · simp only [Interp.counting_pure, CostM.run_pure, Interp.counting_nscale, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hop : (ok && pf) with
      | false => simp
      | true =>
        simp only [Bool.and_eq_true] at hop
        obtain ⟨rfl, -⟩ := hop
        have all := boxBit_spec hv hsv hnv hi hsi hni hr hsr hnr ho hso hno hm hs1 b0 b1 b2 hok
        rw [countP_cells, cnt_full]
        · simp
        · intro k0 k1 k2 a b c d e f
          simp [all k0 k1 k2 a b c d e f]

end spec

theorem D2_sound (plan : List Nat) : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    CostM.exec (D2 plan Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task := by
  intro w c n cost h
  rw [CostM.exec, D2] at h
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
      rw [zoct_zero (env := ⟨w, c⟩) _ _ _ _ _ _ _ _ _ h]
      exact Nat.zero_le _
    | true =>
      have hm := monoLoop_spec (env := ⟨w, c⟩) hlv 1023 _ _ hmono
      exact zoct_spec (env := ⟨w, c⟩) hlv hsv hnv hli hsi hni hlr hsr hnr hlo hso hno hm _ 7 true 1024 0 0 0
        (by omega) (by omega) (by omega) (by omega) _ _ _ h
  · exact absurd h (by
      show ¬ (CostM.fail.run ⟨w, c⟩ [] = some (n, cost))
      simp [CostM.fail])

end Candidate.Zone
