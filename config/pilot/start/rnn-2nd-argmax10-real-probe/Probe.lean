import Protected.N_rnn_2nd_argmax10_real_k1024_s5
import CompactCheck.SpecReal
import CompactCheck.CountedOps

/-!
# A probe for the dry start: the rule for one cell on 1,024 cells of the network

Not a proof of anything worth having: it certifies at most 1,024 of the 2^100 cells, and on this network none
(2 December 2026: the rule runs on 1,020 of them, the other 4 being refused for an end bin or a tie, and
accepts none, since its intervals widen through the ten steps). Its use is to see, before a run, that the Lean
service exports this network on real inputs, tests its table of cut-point bounds, compiles a module against it,
checks a soundness theorem under that table, runs the compiled checker and scores it, and how long that takes.

The cells are those whose first nine positions hold the bins `firstBins` and whose last position takes every
bin (`prefixCells`), built without `allInputs`: a compiled checker that mentions `allInputs task.space` builds
the whole list of 2^100 cells before anything else. They are a sublist of all cells for any space, which is all
the soundness needs.
-/

namespace Candidate.Probe

open CompactCheck Protected.N_rnn_2nd_argmax10_real_k1024_s5

/-- The rule for one cell (`I.rcell`) on each cell of `xs`, counting the passes; each call is billed. -/
def countCells (I : Interp) (g : Graph) (task : RTask) : List Input → I.M I.N
  | [] => pure I.nzero
  | x :: xs => do
    let ok ← I.rcell g task x
    let n ← countCells I g task xs
    pure (I.nadd (I.countB ok) n)

/-- The cells of the space whose positions but the last hold the bins `pre` and whose last position takes
    every bin; none when a bin of `pre` is not one of its position's. -/
def prefixCells : List Nat → List Nat → List Input
  | [], [v] => (List.range v).map fun t => [t]
  | p :: ps, v :: vs => if p < v then (prefixCells ps vs).map (p :: ·) else []
  | _, _ => []

/-- Nine distinct bins, none at an end. -/
def firstBins : List Nat := [600, 560, 520, 480, 440, 400, 360, 320, 280]

/-- The checker: the cells whose first nine bins are `firstBins`. -/
def D : Checker := fun I => countCells I graph task (prefixCells firstBins task.space)

open Classical in
/-- `countCells` never counts more than the cells that are right, for any weights and bill. -/
theorem countCells_le (env : Env) : ∀ (xs : List Input) (c : Cost) (n : Nat) (c' : Cost),
    (countCells Interp.counting graph task xs).run env c = some (n, c') →
    n ≤ xs.countP (fun x => decide (CellRight graph env.weights task x))
  | [], c, n, c', h => by
    simp only [countCells, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | x :: xs, c, n, c', h => by
    simp only [countCells, CostM.run_bind] at h
    split at h
    · rename_i ok c1 hs
      split at h
      · rename_i m c2 hm
        have ih := countCells_le env xs c1 m c2 hm
        rw [List.countP_cons]
        simp only [CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
        cases ok with
        | false => simp only [Bool.cond_false, Nat.add_eq] at h; omega
        | true =>
          have hc : CellRight graph env.weights task x := CostM.rcell_cellRight hs
          simp only [Bool.cond_true, Nat.add_eq] at h
          simp only [hc, decide_true, ite_true]
          omega
      · cases h
    · cases h

/-- A list's image under `f t` is a sublist of the list's flat map under `f` when `t` is in it. -/
theorem sublist_flatMap_of_mem {f : Nat → List Input} {t : Nat} {l : List Nat} (ht : t ∈ l) :
    List.Sublist (f t) (l.flatMap f) := by
  obtain ⟨s, s', rfl⟩ := List.append_of_mem ht
  rw [List.flatMap_append, List.flatMap_cons]
  exact List.Sublist.trans (List.sublist_append_left _ _) (List.sublist_append_right _ _)

/-- The cells with a given prefix are a sublist of all cells, for any space. -/
theorem prefixCells_sublist : ∀ (pre space : List Nat), List.Sublist (prefixCells pre space) (allInputs space)
  | [], [] => by simp only [prefixCells]; exact List.nil_sublist _
  | [], [v] => by
    have h : allInputs [v] = (List.range v).map fun t => [t] := by
      simp only [allInputs, List.map_cons, List.map_nil]
      induction List.range v with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl
    rw [h]; simp only [prefixCells]; exact List.Sublist.refl _
  | [], _ :: _ :: _ => by simp only [prefixCells]; exact List.nil_sublist _
  | _ :: _, [] => by simp only [prefixCells]; exact List.nil_sublist _
  | p :: ps, v :: vs => by
    simp only [prefixCells]
    split
    · rename_i hp
      show List.Sublist _ ((List.range v).flatMap fun t => (allInputs vs).map (t :: ·))
      exact List.Sublist.trans ((prefixCells_sublist ps vs).map (p :: ·))
        (sublist_flatMap_of_mem (f := fun t => (allInputs vs).map (t :: ·)) (List.mem_range.mpr hp))
    · exact List.nil_sublist _

theorem D_sound : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro w c n cost hq h
  apply cellsBound_of_le hq
  unfold numCellsRight
  -- Rewritten, not left to unification: unifying `D` with `countCells` unfolds `task.space`, and at 1,024 bins
  -- `List.range 1024` reaches Lean's recursion limit.
  rw [CostM.exec, D] at h
  exact Nat.le_trans (countCells_le ⟨w, c⟩ (prefixCells firstBins task.space) [] n cost h)
    (prefixCells_sublist firstBins task.space).countP_le

end Candidate.Probe
