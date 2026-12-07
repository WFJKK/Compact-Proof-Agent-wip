import Candidate.BoxChk
import Candidate.Sem

/-! # The affine-form box test, as pure rational functions, and its soundness over ℝ -/

namespace Candidate.Affine

open CompactCheck Candidate.BoxChk Candidate.Sem

/-! ## Pure rational versions of the checker's helpers -/

def zeroQ : AF ℚ := ⟨0, 0, 0, 0, 0⟩

def inpAFQ (p : Nat) (a : ℚ) : AF ℚ :=
  ⟨if p = 0 then a else 0, if p = 1 then a else 0, if p = 2 then a else 0, 0, 0⟩

def addScaledQ (acc : AF ℚ) (r : ℚ) (F : AF ℚ) : AF ℚ :=
  ⟨acc.c0 + r * F.c0, acc.c1 + r * F.c1, acc.c2 + r * F.c2,
    acc.elo + min (0 + r * F.elo) (0 + r * F.ehi), acc.ehi + max (0 + r * F.elo) (0 + r * F.ehi)⟩

def linCombQ (acc : AF ℚ) : List ℚ → List (AF ℚ) → AF ℚ
  | r :: rs, F :: Fs => linCombQ (addScaledQ acc r F) rs Fs
  | _, _ => acc

def rangeLoQ (bb : BB ℚ) (F : AF ℚ) : ℚ :=
  F.elo + min (0 + F.c0 * bb.L0) (0 + F.c0 * bb.U0) + min (0 + F.c1 * bb.L1) (0 + F.c1 * bb.U1)
    + min (0 + F.c2 * bb.L2) (0 + F.c2 * bb.U2)

def rangeHiQ (bb : BB ℚ) (F : AF ℚ) : ℚ :=
  F.ehi + max (0 + F.c0 * bb.L0) (0 + F.c0 * bb.U0) + max (0 + F.c1 * bb.L1) (0 + F.c1 * bb.U1)
    + max (0 + F.c2 * bb.L2) (0 + F.c2 * bb.U2)

def reluQ (F : AF ℚ) (zlo zhi : ℚ) : AF ℚ :=
  let neg := decide (zhi + zlo ≤ 0)
  ⟨cond neg 0 F.c0, cond neg 0 F.c1, cond neg 0 F.c2, cond neg 0 F.elo,
    cond neg (max zhi 0) (max F.ehi (F.ehi - zlo))⟩

def unitQ (bb : BB ℚ) (p : Nat) (a : ℚ) (row : List ℚ) (Fs : List (AF ℚ)) : AF ℚ :=
  let z := linCombQ (inpAFQ p a) row Fs
  reluQ z (rangeLoQ bb z) (rangeHiQ bb z)

def layerQ (bb : BB ℚ) (p : Nat) (Fs : List (AF ℚ)) : List ℚ → List (List ℚ) → List (AF ℚ)
  | a :: as, row :: rows => unitQ bb p a row Fs :: layerQ bb p Fs as rows
  | _, _ => []

def subListQ : List ℚ → List ℚ → List ℚ
  | x :: xs, y :: ys => (x - y) :: subListQ xs ys
  | _, _ => []

def marginQ (bb : BB ℚ) (Fs : List (AF ℚ)) (rol roj : List ℚ) : Bool :=
  decide (0 < rangeLoQ bb (linCombQ zeroQ (subListQ rol roj) Fs))

def testBoxQ (net : Net ℚ) (bb : BB ℚ) (l : Nat) : Bool :=
  let F1 := layerQ bb 0 [] net.a (net.R.map fun _ => [])
  let F2 := layerQ bb 1 F1 net.a net.R
  let F3 := layerQ bb 2 F2 net.a net.R
  let rol := net.ro.getD l []
  let j1 := if l = 0 then 1 else 0
  let j2 := if l = 2 then 1 else 2
  marginQ bb F3 rol (net.ro.getD j1 []) && marginQ bb F3 rol (net.ro.getD j2 [])

/-! ## What a form means over the reals -/

/-- `F` represents the value `v` at `(x0, x1, x2)`: `v - c·x` is within the error interval. -/
def Rep (F : AF ℚ) (x0 x1 x2 v : ℝ) : Prop :=
  (F.elo : ℝ) ≤ v - ((F.c0 : ℝ) * x0 + (F.c1 : ℝ) * x1 + (F.c2 : ℝ) * x2) ∧
    v - ((F.c0 : ℝ) * x0 + (F.c1 : ℝ) * x1 + (F.c2 : ℝ) * x2) ≤ (F.ehi : ℝ)

def InBB (bb : BB ℚ) (x0 x1 x2 : ℝ) : Prop :=
  (bb.L0 : ℝ) ≤ x0 ∧ x0 ≤ (bb.U0 : ℝ) ∧ (bb.L1 : ℝ) ≤ x1 ∧ x1 ≤ (bb.U1 : ℝ) ∧
    (bb.L2 : ℝ) ≤ x2 ∧ x2 ≤ (bb.U2 : ℝ)

theorem rep_congr {F : AF ℚ} {x0 x1 x2 v v' : ℝ} (h : Rep F x0 x1 x2 v) (e : v = v') :
    Rep F x0 x1 x2 v' := e ▸ h

theorem rep_zero (x0 x1 x2 : ℝ) : Rep zeroQ x0 x1 x2 0 := by
  simp [Rep, zeroQ]

theorem rep_inp0 (a : ℚ) (x0 x1 x2 : ℝ) : Rep (inpAFQ 0 a) x0 x1 x2 (x0 * a) := by
  refine ⟨?_, ?_⟩ <;> simp [inpAFQ] <;> linarith

theorem rep_inp1 (a : ℚ) (x0 x1 x2 : ℝ) : Rep (inpAFQ 1 a) x0 x1 x2 (x1 * a) := by
  refine ⟨?_, ?_⟩ <;> simp [inpAFQ] <;> linarith

theorem rep_inp2 (a : ℚ) (x0 x1 x2 : ℝ) : Rep (inpAFQ 2 a) x0 x1 x2 (x2 * a) := by
  refine ⟨?_, ?_⟩ <;> simp [inpAFQ] <;> linarith

theorem rep_addScaled {acc F : AF ℚ} {x0 x1 x2 v u : ℝ} (r : ℚ)
    (ha : Rep acc x0 x1 x2 v) (hF : Rep F x0 x1 x2 u) :
    Rep (addScaledQ acc r F) x0 x1 x2 (v + r * u) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hF
  simp only [Rep, addScaledQ, zero_add]
  push_cast
  rcases le_or_gt 0 (r : ℝ) with hr | hr
  · have e1 := mul_le_mul_of_nonneg_left h3 hr
    have e2 := mul_le_mul_of_nonneg_left h4 hr
    constructor
    · have := min_le_left ((r : ℝ) * F.elo) (r * F.ehi)
      linarith
    · have := le_max_right ((r : ℝ) * F.elo) (r * F.ehi)
      linarith
  · have e1 := mul_le_mul_of_nonpos_left h3 hr.le
    have e2 := mul_le_mul_of_nonpos_left h4 hr.le
    constructor
    · have := min_le_right ((r : ℝ) * F.elo) (r * F.ehi)
      linarith
    · have := le_max_left ((r : ℝ) * F.elo) (r * F.ehi)
      linarith

theorem min_mul_le {c L U x : ℝ} (hL : L ≤ x) (hU : x ≤ U) : min (c * L) (c * U) ≤ c * x := by
  rcases le_or_gt 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hL hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hU hc.le)

theorem le_max_mul {c L U x : ℝ} (hL : L ≤ x) (hU : x ≤ U) : c * x ≤ max (c * L) (c * U) := by
  rcases le_or_gt 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hU hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hL hc.le).trans (le_max_left _ _)

theorem range_sound {bb : BB ℚ} {F : AF ℚ} {x0 x1 x2 v : ℝ} (hF : Rep F x0 x1 x2 v)
    (hx : InBB bb x0 x1 x2) : (rangeLoQ bb F : ℝ) ≤ v ∧ v ≤ (rangeHiQ bb F : ℝ) := by
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨l0, u0, l1, u1, l2, u2⟩ := hx
  simp only [rangeLoQ, rangeHiQ, zero_add]
  push_cast
  have a0 := min_mul_le (c := (F.c0 : ℝ)) l0 u0
  have a1 := min_mul_le (c := (F.c1 : ℝ)) l1 u1
  have a2 := min_mul_le (c := (F.c2 : ℝ)) l2 u2
  have b0 := le_max_mul (c := (F.c0 : ℝ)) l0 u0
  have b1 := le_max_mul (c := (F.c1 : ℝ)) l1 u1
  have b2 := le_max_mul (c := (F.c2 : ℝ)) l2 u2
  constructor <;> linarith

theorem rep_relu {F : AF ℚ} {x0 x1 x2 v : ℝ} {zlo zhi : ℚ} (hF : Rep F x0 x1 x2 v)
    (hlo : (zlo : ℝ) ≤ v) (hhi : v ≤ (zhi : ℝ)) : Rep (reluQ F zlo zhi) x0 x1 x2 (max v 0) := by
  obtain ⟨h1, h2⟩ := hF
  by_cases hn : zhi + zlo ≤ 0
  · have e : decide (zhi + zlo ≤ 0) = true := decide_eq_true hn
    simp only [reluQ, e, Bool.cond_true, Rep]
    push_cast
    refine ⟨by simp, ?_⟩
    simp only [zero_mul, add_zero, sub_zero]
    exact max_le_max hhi (le_refl 0)
  · have e : decide (zhi + zlo ≤ 0) = false := decide_eq_false hn
    simp only [reluQ, e, Bool.cond_false, Rep]
    push_cast
    rcases le_or_gt 0 v with hv | hv
    · rw [max_eq_left hv]
      exact ⟨h1, h2.trans (le_max_left _ _)⟩
    · rw [max_eq_right hv.le]
      constructor
      · linarith
      · have := le_max_right (F.ehi : ℝ) (F.ehi - zlo)
        linarith

theorem rep_unit0 (bb : BB ℚ) (p : Nat) (a : ℚ) {x0 x1 x2 v : ℝ} (hx : InBB bb x0 x1 x2)
    (hinp : Rep (inpAFQ p a) x0 x1 x2 v) : Rep (unitQ bb p a [] []) x0 x1 x2 (max v 0) := by
  have hr := range_sound hinp hx
  have e : unitQ bb p a [] [] =
      reluQ (inpAFQ p a) (rangeLoQ bb (inpAFQ p a)) (rangeHiQ bb (inpAFQ p a)) := rfl
  rw [e]
  exact rep_relu hinp hr.1 hr.2

theorem rep_unit4 (bb : BB ℚ) (p : Nat) (a r0 r1 r2 r3 : ℚ) {G0 G1 G2 G3 : AF ℚ}
    {x0 x1 x2 v u0 u1 u2 u3 : ℝ} (hx : InBB bb x0 x1 x2) (hinp : Rep (inpAFQ p a) x0 x1 x2 v)
    (g0 : Rep G0 x0 x1 x2 u0) (g1 : Rep G1 x0 x1 x2 u1) (g2 : Rep G2 x0 x1 x2 u2)
    (g3 : Rep G3 x0 x1 x2 u3) :
    Rep (unitQ bb p a [r0, r1, r2, r3] [G0, G1, G2, G3]) x0 x1 x2
      (max (v + r0 * u0 + r1 * u1 + r2 * u2 + r3 * u3) 0) := by
  have hz := rep_addScaled r3 (rep_addScaled r2 (rep_addScaled r1 (rep_addScaled r0 hinp g0) g1) g2) g3
  have hr := range_sound hz hx
  have e : unitQ bb p a [r0, r1, r2, r3] [G0, G1, G2, G3] =
      reluQ (addScaledQ (addScaledQ (addScaledQ (addScaledQ (inpAFQ p a) r0 G0) r1 G1) r2 G2) r3 G3)
        (rangeLoQ bb (addScaledQ (addScaledQ (addScaledQ (addScaledQ (inpAFQ p a) r0 G0) r1 G1) r2 G2) r3 G3))
        (rangeHiQ bb (addScaledQ (addScaledQ (addScaledQ (addScaledQ (inpAFQ p a) r0 G0) r1 G1) r2 G2) r3 G3)) :=
    rfl
  rw [e]
  exact rep_relu hz hr.1 hr.2

theorem margin_sound (bb : BB ℚ) {G0 G1 G2 G3 : AF ℚ} (cl0 cl1 cl2 cl3 cj0 cj1 cj2 cj3 : ℚ)
    {x0 x1 x2 u0 u1 u2 u3 : ℝ} (hx : InBB bb x0 x1 x2)
    (g0 : Rep G0 x0 x1 x2 u0) (g1 : Rep G1 x0 x1 x2 u1) (g2 : Rep G2 x0 x1 x2 u2)
    (g3 : Rep G3 x0 x1 x2 u3)
    (hm : marginQ bb [G0, G1, G2, G3] [cl0, cl1, cl2, cl3] [cj0, cj1, cj2, cj3] = true) :
    u0 * (cj0 : ℝ) + (u1 * (cj1 : ℝ) + (u2 * (cj2 : ℝ) + (u3 * (cj3 : ℝ) + 0))) <
      u0 * (cl0 : ℝ) + (u1 * (cl1 : ℝ) + (u2 * (cl2 : ℝ) + (u3 * (cl3 : ℝ) + 0))) := by
  have e : marginQ bb [G0, G1, G2, G3] [cl0, cl1, cl2, cl3] [cj0, cj1, cj2, cj3] =
      decide (0 < rangeLoQ bb (addScaledQ (addScaledQ (addScaledQ (addScaledQ zeroQ (cl0 - cj0) G0)
        (cl1 - cj1) G1) (cl2 - cj2) G2) (cl3 - cj3) G3)) := rfl
  rw [e, decide_eq_true_eq] at hm
  have hR := rep_addScaled (cl3 - cj3) (rep_addScaled (cl2 - cj2) (rep_addScaled (cl1 - cj1)
    (rep_addScaled (cl0 - cj0) (rep_zero x0 x1 x2) g0) g1) g2) g3
  have hr := (range_sound hR hx).1
  have hm' : (0 : ℝ) < ((rangeLoQ bb (addScaledQ (addScaledQ (addScaledQ (addScaledQ zeroQ (cl0 - cj0) G0)
        (cl1 - cj1) G1) (cl2 - cj2) G2) (cl3 - cj3) G3) : ℚ) : ℝ) := Rat.cast_pos.mpr hm
  push_cast at hr
  linarith

/-! ## The network's forms -/

def netOf (A R C : Nat → ℚ) : Net ℚ :=
  ⟨[A 0, A 1, A 2, A 3],
   [[R 0, R 1, R 2, R 3], [R 4, R 5, R 6, R 7], [R 8, R 9, R 10, R 11], [R 12, R 13, R 14, R 15]],
   [[C 0, C 1, C 2, C 3], [C 4, C 5, C 6, C 7], [C 8, C 9, C 10, C 11]]⟩

def F1 (bb : BB ℚ) (A : Nat → ℚ) (u : Nat) : AF ℚ := unitQ bb 0 (A u) [] []
def F2 (bb : BB ℚ) (A R : Nat → ℚ) (u : Nat) : AF ℚ :=
  unitQ bb 1 (A u) [R (4 * u), R (4 * u + 1), R (4 * u + 2), R (4 * u + 3)]
    [F1 bb A 0, F1 bb A 1, F1 bb A 2, F1 bb A 3]
def F3 (bb : BB ℚ) (A R : Nat → ℚ) (u : Nat) : AF ℚ :=
  unitQ bb 2 (A u) [R (4 * u), R (4 * u + 1), R (4 * u + 2), R (4 * u + 3)]
    [F2 bb A R 0, F2 bb A R 1, F2 bb A R 2, F2 bb A R 3]
def F3s (bb : BB ℚ) (A R : Nat → ℚ) : List (AF ℚ) := [F3 bb A R 0, F3 bb A R 1, F3 bb A R 2, F3 bb A R 3]
def row (C : Nat → ℚ) (j : Nat) : List ℚ := [C (4 * j), C (4 * j + 1), C (4 * j + 2), C (4 * j + 3)]

theorem testBoxQ_netOf0 (A R C : Nat → ℚ) (bb : BB ℚ) : testBoxQ (netOf A R C) bb 0 =
    (marginQ bb (F3s bb A R) (row C 0) (row C 1) && marginQ bb (F3s bb A R) (row C 0) (row C 2)) := rfl
theorem testBoxQ_netOf1 (A R C : Nat → ℚ) (bb : BB ℚ) : testBoxQ (netOf A R C) bb 1 =
    (marginQ bb (F3s bb A R) (row C 1) (row C 0) && marginQ bb (F3s bb A R) (row C 1) (row C 2)) := rfl
theorem testBoxQ_netOf2 (A R C : Nat → ℚ) (bb : BB ℚ) : testBoxQ (netOf A R C) bb 2 =
    (marginQ bb (F3s bb A R) (row C 2) (row C 0) && marginQ bb (F3s bb A R) (row C 2) (row C 1)) := rfl

/-- **The box test is sound**: when it passes for the label `l`, every point of the box has the logit
    of `l` strictly above the others. -/
theorem testBoxQ_sound (A R C : Nat → ℚ) (bb : BB ℚ) (l : Nat) (hl : l < 3)
    (h : testBoxQ (netOf A R C) bb l = true) (x0 x1 x2 : ℝ) (hx : InBB bb x0 x1 x2) :
    ∀ j, j < 3 → j ≠ l →
      logit (fun i => (A i : ℝ)) (fun i => (R i : ℝ)) (fun i => (C i : ℝ)) x0 x1 x2 j <
        logit (fun i => (A i : ℝ)) (fun i => (R i : ℝ)) (fun i => (C i : ℝ)) x0 x1 x2 l := by
  have H1 : ∀ u, Rep (F1 bb A u) x0 x1 x2 (h1 (fun i => (A i : ℝ)) x0 u) := fun u =>
    rep_unit0 bb 0 (A u) hx (rep_inp0 (A u) x0 x1 x2)
  have H2 : ∀ u, Rep (F2 bb A R u) x0 x1 x2 (h2 (fun i => (A i : ℝ)) (fun i => (R i : ℝ)) x0 x1 u) := by
    intro u
    have := rep_unit4 bb 1 (A u) (R (4 * u)) (R (4 * u + 1)) (R (4 * u + 2)) (R (4 * u + 3)) hx
      (rep_inp1 (A u) x0 x1 x2) (H1 0) (H1 1) (H1 2) (H1 3)
    refine rep_congr this ?_
    simp only [h2, dot4]
    congr 1
    ring
  have H3 : ∀ u, Rep (F3 bb A R u) x0 x1 x2
      (h3 (fun i => (A i : ℝ)) (fun i => (R i : ℝ)) x0 x1 x2 u) := by
    intro u
    have := rep_unit4 bb 2 (A u) (R (4 * u)) (R (4 * u + 1)) (R (4 * u + 2)) (R (4 * u + 3)) hx
      (rep_inp2 (A u) x0 x1 x2) (H2 0) (H2 1) (H2 2) (H2 3)
    refine rep_congr this ?_
    simp only [h3, dot4]
    congr 1
    ring
  have M : ∀ j l, marginQ bb (F3s bb A R) (row C l) (row C j) = true →
      logit (fun i => (A i : ℝ)) (fun i => (R i : ℝ)) (fun i => (C i : ℝ)) x0 x1 x2 j <
        logit (fun i => (A i : ℝ)) (fun i => (R i : ℝ)) (fun i => (C i : ℝ)) x0 x1 x2 l := by
    intro j l hm
    exact margin_sound bb (C (4 * l)) (C (4 * l + 1)) (C (4 * l + 2)) (C (4 * l + 3))
      (C (4 * j)) (C (4 * j + 1)) (C (4 * j + 2)) (C (4 * j + 3)) hx (H3 0) (H3 1) (H3 2) (H3 3) hm
  intro j hj hjl
  interval_cases l
  · rw [testBoxQ_netOf0, Bool.and_eq_true] at h
    interval_cases j
    · exact absurd rfl hjl
    · exact M 1 0 h.1
    · exact M 2 0 h.2
  · rw [testBoxQ_netOf1, Bool.and_eq_true] at h
    interval_cases j
    · exact M 0 1 h.1
    · exact absurd rfl hjl
    · exact M 2 1 h.2
  · rw [testBoxQ_netOf2, Bool.and_eq_true] at h
    interval_cases j
    · exact M 0 2 h.1
    · exact M 1 2 h.2
    · exact absurd rfl hjl

end Candidate.Affine
