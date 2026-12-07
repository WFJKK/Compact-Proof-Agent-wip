import Candidate.Cells

/-! # Counting: cells in a box, the split partition, and the recursion `go` -/

namespace Candidate.Count

open CompactCheck Candidate.BoxChk Candidate.Cells Protected.N_rnn_2nd_argmax3_real_k1024_s0

/-! ## Cells in a box -/

theorem countP_flatMap' {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ l : List α, (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, countP_flatMap' p f l]

theorem sum_cond (p : Nat → Bool) (m : Nat) :
    ∀ l : List Nat, (l.map fun t => cond (p t) m 0).sum = l.countP p * m
  | [] => by simp
  | t :: l => by
    rw [List.map_cons, List.sum_cons, List.countP_cons, sum_cond p m l]
    cases p t <;> simp [Nat.succ_mul, Nat.add_comm]

theorem countP_cons (p : Nat → Bool) (q : Input → Bool) (v : Nat) (vs : List Nat) :
    (allInputs (v :: vs)).countP (fun x => p (x.getD 0 0) && q x.tail) =
      (List.range v).countP p * (allInputs vs).countP q := by
  rw [allInputs, countP_flatMap', ← sum_cond]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [List.countP_map]
  cases h : p t
  · simp [Function.comp_def, h]
  · simp [Function.comp_def, h]

theorem countP_range (a b : Nat) : ∀ K, (List.range K).countP (rng a b) = min b K - min a K
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.countP_append, countP_range a b K, List.countP_cons, List.countP_nil]
    simp only [rng, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : a ≤ K <;> by_cases h2 : K < b <;> simp [h1, h2] <;> omega

theorem countP_inBox (K : Nat) (b : BoxChk.Box) :
    (allInputs [K, K, K]).countP (inBox b) =
      (min b.b0 K - min b.a0 K) * ((min b.b1 K - min b.a1 K) * ((min b.b2 K - min b.a2 K) * 1)) := by
  have h3 := countP_cons (rng b.a0 b.b0)
    (fun y => rng b.a1 b.b1 (y.getD 0 0) && rng b.a2 b.b2 (y.tail.getD 0 0)) K [K, K]
  have h2 := countP_cons (rng b.a1 b.b1) (fun z => rng b.a2 b.b2 (z.getD 0 0)) K [K]
  have h1 := countP_cons (rng b.a2 b.b2) (fun _ => true) K []
  have h0 : (allInputs []).countP (fun _ => true) = 1 := rfl
  simp only [Bool.and_true, h0] at h1
  simp only [h1] at h2
  simp only [h2] at h3
  rw [← countP_range, ← countP_range, ← countP_range]
  exact h3

/-- The volume of a valid box is the number of its cells. -/
theorem vol_eq_countP {K : Nat} {b : BoxChk.Box} (h0 : b.a0 ≤ b.b0) (h0K : b.b0 ≤ K)
    (h1 : b.a1 ≤ b.b1) (h1K : b.b1 ≤ K) (h2 : b.a2 ≤ b.b2) (h2K : b.b2 ≤ K) :
    b.vol = (allInputs [K, K, K]).countP (inBox b) := by
  rw [countP_inBox, Box.vol, Nat.min_eq_left h0K, Nat.min_eq_left (h0.trans h0K), Nat.min_eq_left h1K,
    Nat.min_eq_left (h1.trans h1K), Nat.min_eq_left h2K, Nat.min_eq_left (h2.trans h2K)]
  ring

/-! ## The split partitions a box -/

theorem split_partition (b : BoxChk.Box) (x : Input) :
    (inBox b x = true ↔ inBox (splitBox b).1 x = true ∨ inBox (splitBox b).2 x = true) ∧
      ¬(inBox (splitBox b).1 x = true ∧ inBox (splitBox b).2 x = true) := by
  simp only [Cells.inBox, rng, splitBox, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at * <;> omega

theorem countP_split {α : Type} (P P1 P2 : α → Bool)
    (hiff : ∀ x, P x = true ↔ (P1 x = true ∨ P2 x = true))
    (hdis : ∀ x, ¬(P1 x = true ∧ P2 x = true)) :
    ∀ l : List α, l.countP P = l.countP P1 + l.countP P2
  | [] => rfl
  | a :: l => by
    rw [List.countP_cons, List.countP_cons, List.countP_cons, countP_split P P1 P2 hiff hdis l]
    have h := hiff a
    have d := hdis a
    cases hP : P a <;> cases h1 : P1 a <;> cases h2 : P2 a <;> simp_all <;> omega

open Classical in
/-- The right cells of `space` that lie in the box `b`. -/
noncomputable def cnt (w : Weights ℚ) (space : List Nat) (b : BoxChk.Box) : Nat :=
  (allInputs space).countP (fun x => inBox b x && decide (CellRight graph w task x))

theorem cnt_split (w : Weights ℚ) (space : List Nat) (b : BoxChk.Box) :
    cnt w space b = cnt w space (splitBox b).1 + cnt w space (splitBox b).2 := by
  unfold cnt
  apply countP_split
  · intro x
    simp only [Bool.and_eq_true]
    have := (split_partition b x).1
    constructor
    · rintro ⟨h1, h2⟩
      rcases this.mp h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨this.mpr (Or.inl h1), h2⟩
      · exact ⟨this.mpr (Or.inr h1), h2⟩
  · intro x
    simp only [Bool.and_eq_true]
    rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
    exact (split_partition b x).2 ⟨h1, h2⟩

/-! ## The recursion -/

/-- The children computation of `go`, as `go` inlines it. -/
def childrenM (net : Net Q) (P : Params) (K fuel : Nat) (b : BoxChk.Box) (f' : Bool) : CostM Nat :=
  if (decideBox P b).2 then
    let bs := splitBox b
    go Interp.counting net (childP P b) K fuel bs.1 f' >>= fun n1 =>
      go Interp.counting net (childP P b) K fuel bs.2 f' >>= fun n2 => pure (n1 + n2)
  else pure 0

theorem go_le (net : Net Q) (K : Nat) (env : Env) (space : List Nat)
    (H : ∀ (b : BoxChk.Box) (l : Nat) (c c' : Cost), boxLabel K b = some l →
      (testBox Interp.counting net b l).run env c = some (true, c') → b.vol ≤ cnt env.weights space b) :
    ∀ (fuel : Nat) (P : Params) (b : BoxChk.Box) (f : Bool) (c c' : Cost) (n : Nat),
      (go Interp.counting net P K fuel b f).run env c = some (n, c') →
      n ≤ cond f 0 (cnt env.weights space b)
  | 0, P, b, f, c, c', n, h => by
    simp only [go, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    cases f <;> simp
  | fuel + 1, P, b, f, c, c', n, h => by
    have IH := go_le net K env space H fuel
    have children_le : ∀ (f' : Bool) (c c' : Cost) (n : Nat),
        (childrenM net P K fuel b f').run env c = some (n, c') → n ≤ cond f' 0 (cnt env.weights space b) := by
      intro f' c c' n h
      unfold childrenM at h
      split at h
      · simp only [CostM.run_bind, CostM.run_pure] at h
        split at h
        · rename_i n1 c1 e1
          split at h
          · rename_i n2 c2 e2
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have i1 := IH (childP P b) (splitBox b).1 f' c c1 n1 e1
            have i2 := IH (childP P b) (splitBox b).2 f' c1 c2 n2 e2
            rw [cnt_split]
            cases f' <;> simp at i1 i2 ⊢ <;> omega
          · cases h
        · cases h
      · simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        cases f' <;> simp
    simp only [go, Interp.counting_bind, CostM.run_bind] at h
    split at h
    · split at h
      · rename_i l hl
        simp only [CostM.run_bind, Interp.counting_bnot_run, Interp.counting_band_run,
          Interp.counting_bor_run] at h
        split at h
        · rename_i ok c1 e1
          split at h
          · rename_i m c2 e2
            simp only [Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have hm := children_le (f || ok) _ _ m e2
            have hv : ok = true → b.vol ≤ cnt env.weights space b := fun hok =>
              H b l c c1 hl (hok ▸ e1)
            cases f <;> cases ok <;> simp at hm hv ⊢ <;> omega
          · cases h
        · cases h
      · exact children_le f c c' n h
    · exact children_le f c c' n h

end Candidate.Count
