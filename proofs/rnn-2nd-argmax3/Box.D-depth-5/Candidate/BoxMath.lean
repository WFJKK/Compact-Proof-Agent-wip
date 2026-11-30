import Candidate.CellProof

namespace Candidate.BoxMath

open CompactCheck Candidate.Cell

/-! ## Linear forms on a box: minimum at a corner -/

def ev (A : ℚ × ℚ × ℚ) (v0 v1 v2 : ℚ) : ℚ := A.1 * v0 + A.2.1 * v1 + A.2.2 * v2

theorem box_le (A : ℚ × ℚ × ℚ) {l0 u0 l1 u1 l2 u2 v0 v1 v2 P : ℚ}
    (h0 : l0 ≤ v0) (h0' : v0 ≤ u0) (h1 : l1 ≤ v1) (h1' : v1 ≤ u1) (h2 : l2 ≤ v2) (h2' : v2 ≤ u2)
    (ca : P ≤ ev A l0 l1 l2) (cb : P ≤ ev A l0 l1 u2) (cc : P ≤ ev A l0 u1 l2) (cd : P ≤ ev A l0 u1 u2)
    (ce : P ≤ ev A u0 l1 l2) (cf : P ≤ ev A u0 l1 u2) (cg : P ≤ ev A u0 u1 l2) (ch : P ≤ ev A u0 u1 u2) :
    P ≤ ev A v0 v1 v2 := by
  simp only [ev] at *
  rcases le_total 0 A.1 with s0 | s0 <;> rcases le_total 0 A.2.1 with s1 | s1 <;>
    rcases le_total 0 A.2.2 with s2 | s2
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonpos_left h2' s2]
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonpos_left h2' s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonpos_left h2' s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonpos_left h2' s2]

theorem box_lt (A : ℚ × ℚ × ℚ) {l0 u0 l1 u1 l2 u2 v0 v1 v2 P : ℚ}
    (h0 : l0 ≤ v0) (h0' : v0 ≤ u0) (h1 : l1 ≤ v1) (h1' : v1 ≤ u1) (h2 : l2 ≤ v2) (h2' : v2 ≤ u2)
    (ca : P < ev A l0 l1 l2) (cb : P < ev A l0 l1 u2) (cc : P < ev A l0 u1 l2) (cd : P < ev A l0 u1 u2)
    (ce : P < ev A u0 l1 l2) (cf : P < ev A u0 l1 u2) (cg : P < ev A u0 u1 l2) (ch : P < ev A u0 u1 u2) :
    P < ev A v0 v1 v2 := by
  simp only [ev] at *
  rcases le_total 0 A.1 with s0 | s0 <;> rcases le_total 0 A.2.1 with s1 | s1 <;>
    rcases le_total 0 A.2.2 with s2 | s2
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonpos_left h2' s2]
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonneg_left h0 s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonpos_left h2' s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonpos_left h2' s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonneg_left h2 s2]
  · linarith [mul_le_mul_of_nonpos_left h0' s0, mul_le_mul_of_nonpos_left h1' s1, mul_le_mul_of_nonpos_left h2' s2]

def negL (A : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (-A.1, -A.2.1, -A.2.2)

theorem ev_neg (A : ℚ × ℚ × ℚ) (v0 v1 v2 : ℚ) : ev (negL A) v0 v1 v2 = -ev A v0 v1 v2 := by
  simp only [ev, negL]; ring

theorem box_ge (A : ℚ × ℚ × ℚ) {l0 u0 l1 u1 l2 u2 v0 v1 v2 P : ℚ}
    (h0 : l0 ≤ v0) (h0' : v0 ≤ u0) (h1 : l1 ≤ v1) (h1' : v1 ≤ u1) (h2 : l2 ≤ v2) (h2' : v2 ≤ u2)
    (ca : ev A l0 l1 l2 ≤ P) (cb : ev A l0 l1 u2 ≤ P) (cc : ev A l0 u1 l2 ≤ P) (cd : ev A l0 u1 u2 ≤ P)
    (ce : ev A u0 l1 l2 ≤ P) (cf : ev A u0 l1 u2 ≤ P) (cg : ev A u0 u1 l2 ≤ P) (ch : ev A u0 u1 u2 ≤ P) :
    ev A v0 v1 v2 ≤ P := by
  have := box_le (negL A) (P := -P) h0 h0' h1 h1' h2 h2' (by rw [ev_neg]; linarith) (by rw [ev_neg]; linarith)
    (by rw [ev_neg]; linarith) (by rw [ev_neg]; linarith) (by rw [ev_neg]; linarith) (by rw [ev_neg]; linarith)
    (by rw [ev_neg]; linarith) (by rw [ev_neg]; linarith)
  rw [ev_neg] at this
  linarith

/-! ## Functions linear on a box -/

/-- `g` equals the linear form `A` on the box -/
def OnBox (l0 u0 l1 u1 l2 u2 : ℚ) (g : ℚ → ℚ → ℚ → ℚ) (A : ℚ × ℚ × ℚ) : Prop :=
  ∀ v0 v1 v2, l0 ≤ v0 → v0 ≤ u0 → l1 ≤ v1 → v1 ≤ u1 → l2 ≤ v2 → v2 ≤ u2 → g v0 v1 v2 = ev A v0 v1 v2

/-- all `≥ 0` or all `≤ 0` -/
def SignC (xs : List ℚ) : Prop := (∀ x ∈ xs, 0 ≤ x) ∨ (∀ x ∈ xs, x ≤ 0)

theorem SignC_of_sub {xs ys : List ℚ} (h : ∀ x ∈ xs, x ∈ ys) (hs : SignC ys) : SignC xs := by
  rcases hs with hs | hs
  · exact Or.inl fun x hx => hs x (h x hx)
  · exact Or.inr fun x hx => hs x (h x hx)

/-- the 8 corner values of `g` -/
def corners (l0 u0 l1 u1 l2 u2 : ℚ) (g : ℚ → ℚ → ℚ → ℚ) : List ℚ :=
  [g l0 l1 l2, g l0 l1 u2, g l0 u1 l2, g l0 u1 u2, g u0 l1 l2, g u0 l1 u2, g u0 u1 l2, g u0 u1 u2]

theorem relu_lin {l0 u0 l1 u1 l2 u2 : ℚ} (hl0 : l0 ≤ u0) (hl1 : l1 ≤ u1) (hl2 : l2 ≤ u2)
    {g : ℚ → ℚ → ℚ → ℚ} {A : ℚ × ℚ × ℚ} (hg : OnBox l0 u0 l1 u1 l2 u2 g A)
    (hs : SignC (corners l0 u0 l1 u1 l2 u2 g)) :
    ∃ A', OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => max (g v0 v1 v2) 0) A' := by
  have e := fun (v0 v1 v2 : ℚ) (a : l0 ≤ v0) (b : v0 ≤ u0) (c : l1 ≤ v1) (d : v1 ≤ u1) (e : l2 ≤ v2)
    (f : v2 ≤ u2) => hg v0 v1 v2 a b c d e f
  have ca := e l0 l1 l2 le_rfl hl0 le_rfl hl1 le_rfl hl2
  have cb := e l0 l1 u2 le_rfl hl0 le_rfl hl1 hl2 le_rfl
  have cc := e l0 u1 l2 le_rfl hl0 hl1 le_rfl le_rfl hl2
  have cd := e l0 u1 u2 le_rfl hl0 hl1 le_rfl hl2 le_rfl
  have ce := e u0 l1 l2 hl0 le_rfl le_rfl hl1 le_rfl hl2
  have cf := e u0 l1 u2 hl0 le_rfl le_rfl hl1 hl2 le_rfl
  have cg := e u0 u1 l2 hl0 le_rfl hl1 le_rfl le_rfl hl2
  have ch := e u0 u1 u2 hl0 le_rfl hl1 le_rfl hl2 le_rfl
  simp only [SignC, corners, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hs
  rcases hs with hs | hs
  · refine ⟨A, fun v0 v1 v2 a b c d e' f => ?_⟩
    show max (g v0 v1 v2) 0 = ev A v0 v1 v2
    rw [hg v0 v1 v2 a b c d e' f]
    apply max_eq_left
    exact box_le A a b c d e' f (by rw [← ca]; exact hs.1) (by rw [← cb]; exact hs.2.1)
      (by rw [← cc]; exact hs.2.2.1) (by rw [← cd]; exact hs.2.2.2.1) (by rw [← ce]; exact hs.2.2.2.2.1)
      (by rw [← cf]; exact hs.2.2.2.2.2.1) (by rw [← cg]; exact hs.2.2.2.2.2.2.1)
      (by rw [← ch]; exact hs.2.2.2.2.2.2.2)
  · refine ⟨(0, 0, 0), fun v0 v1 v2 a b c d e' f => ?_⟩
    show max (g v0 v1 v2) 0 = ev (0, 0, 0) v0 v1 v2
    simp only [ev, zero_mul, add_zero]
    apply max_eq_right
    rw [hg v0 v1 v2 a b c d e' f]
    exact box_ge A a b c d e' f (by rw [← ca]; exact hs.1) (by rw [← cb]; exact hs.2.1)
      (by rw [← cc]; exact hs.2.2.1) (by rw [← cd]; exact hs.2.2.2.1) (by rw [← ce]; exact hs.2.2.2.2.1)
      (by rw [← cf]; exact hs.2.2.2.2.2.1) (by rw [← cg]; exact hs.2.2.2.2.2.2.1)
      (by rw [← ch]; exact hs.2.2.2.2.2.2.2)

/-! ## The layers -/

def smulL (c : ℚ) (A : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (c * A.1, c * A.2.1, c * A.2.2)
def addL (A B : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (A.1 + B.1, A.2.1 + B.2.1, A.2.2 + B.2.2)

theorem ev_smul (c : ℚ) (A : ℚ × ℚ × ℚ) (v0 v1 v2 : ℚ) : ev (smulL c A) v0 v1 v2 = c * ev A v0 v1 v2 := by
  simp only [ev, smulL]; ring
theorem ev_add (A B : ℚ × ℚ × ℚ) (v0 v1 v2 : ℚ) : ev (addL A B) v0 v1 v2 = ev A v0 v1 v2 + ev B v0 v1 v2 := by
  simp only [ev, addL]; ring

/-- the linear form of `Σ_t g_t R[j,t] + C` -/
def dotL (A : Nat → ℚ × ℚ × ℚ) (tr : Tensor ℚ) (j : Nat) (C : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  addL (addL (addL (addL (smulL (tr.get (j * 4)) (A 0)) (smulL (tr.get (j * 4 + 1)) (A 1)))
    (smulL (tr.get (j * 4 + 2)) (A 2))) (smulL (tr.get (j * 4 + 3)) (A 3))) C

theorem dotq_lin {l0 u0 l1 u1 l2 u2 : ℚ} {g : Nat → ℚ → ℚ → ℚ → ℚ} {A : Nat → ℚ × ℚ × ℚ}
    (hg : ∀ t, t < 4 → OnBox l0 u0 l1 u1 l2 u2 (g t) (A t)) (tr : Tensor ℚ) (j : Nat) (C : ℚ × ℚ × ℚ) :
    OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => dotq (fun t => g t v0 v1 v2) tr j + ev C v0 v1 v2) (dotL A tr j C) := by
  intro v0 v1 v2 a b c d e f
  simp only [dotq, dotL, ev_add, ev_smul, hg 0 (by omega) v0 v1 v2 a b c d e f, hg 1 (by omega) v0 v1 v2 a b c d e f,
    hg 2 (by omega) v0 v1 v2 a b c d e f, hg 3 (by omega) v0 v1 v2 a b c d e f]
  ring

theorem ev_v0 (c v0 v1 v2 : ℚ) : 0 + v0 * c = ev (c, 0, 0) v0 v1 v2 := by simp only [ev]; ring
theorem ev_v1 (c v0 v1 v2 : ℚ) : v1 * c = ev (0, c, 0) v0 v1 v2 := by simp only [ev]; ring
theorem ev_v2 (c v0 v1 v2 : ℚ) : v2 * c = ev (0, 0, c) v0 v1 v2 := by simp only [ev]; ring

/-- the pre-activation of layer 1 -/
def pre1 (ti : Tensor ℚ) (v0 : ℚ) (j : Nat) : ℚ := 0 + v0 * ti.get j
/-- the pre-activation of layer 2 -/
def pre2 (ti tr : Tensor ℚ) (v0 v1 : ℚ) (j : Nat) : ℚ := dotq (h1q ti v0) tr j + v1 * ti.get j
/-- the pre-activation of layer 3 -/
def pre3 (ti tr : Tensor ℚ) (v0 v1 v2 : ℚ) (j : Nat) : ℚ := Bq ti tr v0 v1 j + v2 * ti.get j

theorem pack {l0 u0 l1 u1 l2 u2 : ℚ} {g : Nat → ℚ → ℚ → ℚ → ℚ}
    (h : ∀ j, j < 4 → ∃ A, OnBox l0 u0 l1 u1 l2 u2 (g j) A) :
    ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (g j) (A j) := by
  choose A hA using h
  exact ⟨fun j => if hj : j < 4 then A j hj else (0, 0, 0), fun j hj => by
    show OnBox l0 u0 l1 u1 l2 u2 (g j) (if hj : j < 4 then A j hj else (0, 0, 0))
    have e : (if hj : j < 4 then A j hj else (0, 0, 0)) = A j hj := by simp [hj]
    rw [e]
    exact hA j hj⟩

theorem h1_lin {l0 u0 l1 u1 l2 u2 : ℚ} (hl0 : l0 ≤ u0) (hl1 : l1 ≤ u1) (hl2 : l2 ≤ u2) (ti : Tensor ℚ)
    (hs : ∀ j, j < 4 → SignC [pre1 ti l0 j, pre1 ti u0 j]) :
    ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (fun v0 _ _ => h1q ti v0 j) (A j) := by
  apply pack
  intro j hj
  have hg : OnBox l0 u0 l1 u1 l2 u2 (fun v0 _ _ => pre1 ti v0 j) (ti.get j, 0, 0) := by
    intro v0 v1 v2 _ _ _ _ _ _
    simp only [pre1]
    exact ev_v0 _ _ _ _
  obtain ⟨A, hA⟩ := relu_lin hl0 hl1 hl2 hg (SignC_of_sub (by
    intro x hx
    simp only [corners, List.mem_cons, List.mem_nil_iff, or_false] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rcases hx with h | h | h | h | h | h | h | h <;> simp [h]) (hs j hj))
  exact ⟨A, hA⟩

theorem h2_lin {l0 u0 l1 u1 l2 u2 : ℚ} (hl0 : l0 ≤ u0) (hl1 : l1 ≤ u1) (hl2 : l2 ≤ u2) (ti tr : Tensor ℚ)
    (h1 : ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (fun v0 _ _ => h1q ti v0 j) (A j))
    (hs : ∀ j, j < 4 → SignC [pre2 ti tr l0 l1 j, pre2 ti tr l0 u1 j, pre2 ti tr u0 l1 j, pre2 ti tr u0 u1 j]) :
    ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 _ => h2q ti tr v0 v1 j) (A j) := by
  apply pack
  intro j hj
  obtain ⟨A1, hA1⟩ := h1
  have hg : OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 _ => pre2 ti tr v0 v1 j) (dotL A1 tr j (0, ti.get j, 0)) := by
    have := dotq_lin (g := fun t v0 _ _ => h1q ti v0 t) hA1 tr j (0, ti.get j, 0)
    intro v0 v1 v2 a b c d e f
    have h := this v0 v1 v2 a b c d e f
    show pre2 ti tr v0 v1 j = _
    rw [pre2, ev_v1 (ti.get j) v0 v1 v2]
    exact h
  obtain ⟨A, hA⟩ := relu_lin hl0 hl1 hl2 hg (SignC_of_sub (by
    intro x hx
    simp only [corners, List.mem_cons, List.mem_nil_iff, or_false] at hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rcases hx with h | h | h | h | h | h | h | h <;> simp [h]) (hs j hj))
  exact ⟨A, fun v0 v1 v2 a b c d e f => by
    have := hA v0 v1 v2 a b c d e f
    show h2q ti tr v0 v1 j = _
    rw [h2q]
    exact this⟩

theorem h3_lin {l0 u0 l1 u1 l2 u2 : ℚ} (hl0 : l0 ≤ u0) (hl1 : l1 ≤ u1) (hl2 : l2 ≤ u2) (ti tr : Tensor ℚ)
    (h2 : ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 _ => h2q ti tr v0 v1 j) (A j))
    (hs : ∀ j, j < 4 → SignC (corners l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => pre3 ti tr v0 v1 v2 j))) :
    ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => h3q ti tr v0 v1 v2 j) (A j) := by
  apply pack
  intro j hj
  obtain ⟨A2, hA2⟩ := h2
  have hg : OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => pre3 ti tr v0 v1 v2 j) (dotL A2 tr j (0, 0, ti.get j)) := by
    have := dotq_lin (g := fun t v0 v1 _ => h2q ti tr v0 v1 t) hA2 tr j (0, 0, ti.get j)
    intro v0 v1 v2 a b c d e f
    have h := this v0 v1 v2 a b c d e f
    show pre3 ti tr v0 v1 v2 j = _
    rw [pre3, Bq, ev_v2 (ti.get j) v0 v1 v2]
    exact h
  obtain ⟨A, hA⟩ := relu_lin hl0 hl1 hl2 hg (hs j hj)
  exact ⟨A, fun v0 v1 v2 a b c d e f => by
    have := hA v0 v1 v2 a b c d e f
    show h3q ti tr v0 v1 v2 j = _
    rw [h3q]
    exact this⟩

/-- `Σ_j c_j h_j` in the checker's association -/
def dsum (c h : Nat → ℚ) : ℚ := 0 + c 0 * h 0 + c 1 * h 1 + c 2 * h 2 + c 3 * h 3

def diffL (c : Nat → ℚ) (A : Nat → ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  addL (addL (addL (smulL (c 0) (A 0)) (smulL (c 1) (A 1))) (smulL (c 2) (A 2))) (smulL (c 3) (A 3))

theorem diff_pos {l0 u0 l1 u1 l2 u2 : ℚ} (hl0 : l0 ≤ u0) (hl1 : l1 ≤ u1) (hl2 : l2 ≤ u2) (ti tr : Tensor ℚ)
    (h3 : ∃ A : Nat → ℚ × ℚ × ℚ, ∀ j, j < 4 → OnBox l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => h3q ti tr v0 v1 v2 j) (A j))
    (c : Nat → ℚ)
    (hc : ∀ x ∈ corners l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => dsum c (h3q ti tr v0 v1 v2)), 0 < x) :
    ∀ v0 v1 v2, l0 ≤ v0 → v0 ≤ u0 → l1 ≤ v1 → v1 ≤ u1 → l2 ≤ v2 → v2 ≤ u2 →
      0 < dsum c (h3q ti tr v0 v1 v2) := by
  obtain ⟨A3, hA3⟩ := h3
  have hg : ∀ v0 v1 v2, l0 ≤ v0 → v0 ≤ u0 → l1 ≤ v1 → v1 ≤ u1 → l2 ≤ v2 → v2 ≤ u2 →
      dsum c (h3q ti tr v0 v1 v2) = ev (diffL c A3) v0 v1 v2 := by
    intro v0 v1 v2 a b c' d e f
    have e0 : h3q ti tr v0 v1 v2 0 = ev (A3 0) v0 v1 v2 := hA3 0 (by omega) v0 v1 v2 a b c' d e f
    have e1 : h3q ti tr v0 v1 v2 1 = ev (A3 1) v0 v1 v2 := hA3 1 (by omega) v0 v1 v2 a b c' d e f
    have e2 : h3q ti tr v0 v1 v2 2 = ev (A3 2) v0 v1 v2 := hA3 2 (by omega) v0 v1 v2 a b c' d e f
    have e3 : h3q ti tr v0 v1 v2 3 = ev (A3 3) v0 v1 v2 := hA3 3 (by omega) v0 v1 v2 a b c' d e f
    simp only [dsum, diffL, ev_add, ev_smul, e0, e1, e2, e3]
    ring
  intro v0 v1 v2 a b c' d e f
  simp only [corners, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ := hc
  rw [hg v0 v1 v2 a b c' d e f]
  exact box_lt (diffL c A3) a b c' d e f
    (by rw [← hg l0 l1 l2 le_rfl hl0 le_rfl hl1 le_rfl hl2]; exact ca)
    (by rw [← hg l0 l1 u2 le_rfl hl0 le_rfl hl1 hl2 le_rfl]; exact cb)
    (by rw [← hg l0 u1 l2 le_rfl hl0 hl1 le_rfl le_rfl hl2]; exact cc)
    (by rw [← hg l0 u1 u2 le_rfl hl0 hl1 le_rfl hl2 le_rfl]; exact cd)
    (by rw [← hg u0 l1 l2 hl0 le_rfl le_rfl hl1 le_rfl hl2]; exact ce)
    (by rw [← hg u0 l1 u2 hl0 le_rfl le_rfl hl1 hl2 le_rfl]; exact cf)
    (by rw [← hg u0 u1 l2 hl0 le_rfl hl1 le_rfl le_rfl hl2]; exact cg)
    (by rw [← hg u0 u1 u2 hl0 le_rfl hl1 le_rfl hl2 le_rfl]; exact ch)

/-- The box theorem: constant signs of all pre-activations at the corners (layer by layer) and positive
    `Σ_j c_j h3_j` at the 8 corners give it on the whole box. -/
theorem box_main {l0 u0 l1 u1 l2 u2 : ℚ} (hl0 : l0 ≤ u0) (hl1 : l1 ≤ u1) (hl2 : l2 ≤ u2) (ti tr : Tensor ℚ)
    (hs1 : ∀ j, j < 4 → SignC [pre1 ti l0 j, pre1 ti u0 j])
    (hs2 : ∀ j, j < 4 → SignC [pre2 ti tr l0 l1 j, pre2 ti tr l0 u1 j, pre2 ti tr u0 l1 j, pre2 ti tr u0 u1 j])
    (hs3 : ∀ j, j < 4 → SignC (corners l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => pre3 ti tr v0 v1 v2 j)))
    (c : Nat → ℚ)
    (hc : ∀ x ∈ corners l0 u0 l1 u1 l2 u2 (fun v0 v1 v2 => dsum c (h3q ti tr v0 v1 v2)), 0 < x) :
    ∀ v0 v1 v2, l0 ≤ v0 → v0 ≤ u0 → l1 ≤ v1 → v1 ≤ u1 → l2 ≤ v2 → v2 ≤ u2 →
      0 < dsum c (h3q ti tr v0 v1 v2) :=
  diff_pos hl0 hl1 hl2 ti tr (h3_lin hl0 hl1 hl2 ti tr (h2_lin hl0 hl1 hl2 ti tr (h1_lin hl0 hl1 hl2 ti hs1) hs2) hs3)
    c hc

/-- the logit difference as `dsum` -/
theorem Lq_sub (ti tr tro : Tensor ℚ) (v0 v1 v2 : ℚ) (lab m : Nat) :
    Lq ti tr tro v0 v1 v2 lab - Lq ti tr tro v0 v1 v2 m =
      dsum (fun j => tro.get (lab * 4 + j) - tro.get (m * 4 + j)) (h3q ti tr v0 v1 v2) := by
  simp only [Lq, dotq, dsum, Nat.add_zero]
  ring

end Candidate.BoxMath
