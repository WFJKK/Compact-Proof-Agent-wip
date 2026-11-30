import Candidate.Sem

namespace Candidate.Cell

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Sem

/-! ## The checker -/

/-- `max (acc + v * w[j]) 0` -/
def unit (I : Interp) (acc v : I.V) (name : String) (j : Nat) : I.M I.V := do
  let d ← I.weight name j
  let a ← I.muladd "c" acc v d
  I.max "c" a I.zero

/-- `Σ_t h_t * w[j*4+t]`, the four terms in order from 0. -/
def dot (I : Interp) (h : Nat → I.V) (name : String) (j : Nat) : I.M I.V := do
  let m0 ← I.weight name (j * 4)
  let m1 ← I.weight name (j * 4 + 1)
  let m2 ← I.weight name (j * 4 + 2)
  let m3 ← I.weight name (j * 4 + 3)
  let a ← I.muladd "c" I.zero (h 0) m0
  let b ← I.muladd "c" a (h 1) m1
  let c ← I.muladd "c" b (h 2) m2
  I.muladd "c" c (h 3) m3

/-- The pair block: from v0, v1 the state h2 and B_j = Σ_t h2_t * rec[j, t]. -/
def pairB (I : Interp) (v0 v1 : I.V) : I.M (Nat → I.V) := do
  let h10 ← unit I I.zero v0 "input" 0
  let h11 ← unit I I.zero v0 "input" 1
  let h12 ← unit I I.zero v0 "input" 2
  let h13 ← unit I I.zero v0 "input" 3
  let h1 := fun j => [h10, h11, h12, h13].getD j I.zero
  let p0 ← dot I h1 "recurrent" 0
  let p1 ← dot I h1 "recurrent" 1
  let p2 ← dot I h1 "recurrent" 2
  let p3 ← dot I h1 "recurrent" 3
  let h20 ← unit I p0 v1 "input" 0
  let h21 ← unit I p1 v1 "input" 1
  let h22 ← unit I p2 v1 "input" 2
  let h23 ← unit I p3 v1 "input" 3
  let h2 := fun j => [h20, h21, h22, h23].getD j I.zero
  let b0 ← dot I h2 "recurrent" 0
  let b1 ← dot I h2 "recurrent" 1
  let b2 ← dot I h2 "recurrent" 2
  let b3 ← dot I h2 "recurrent" 3
  pure fun j => [b0, b1, b2, b3].getD j I.zero

/-- One cell: from B and v2 the state h3, the three logits, and the test that the label's logit is
    the strict maximum. -/
def cell (I : Interp) (B : Nat → I.V) (v2 : I.V) (lab : Nat) : I.M I.N := do
  let h30 ← unit I (B 0) v2 "input" 0
  let h31 ← unit I (B 1) v2 "input" 1
  let h32 ← unit I (B 2) v2 "input" 2
  let h33 ← unit I (B 3) v2 "input" 3
  let h3 := fun j => [h30, h31, h32, h33].getD j I.zero
  let L0 ← dot I h3 "readout" 0
  let L1 ← dot I h3 "readout" 1
  let L2 ← dot I h3 "readout" 2
  match lab with
  | 0 => do
    let a ← I.lt "c" L1 L0
    let b ← I.lt "c" L2 L0
    let ok ← I.band "c" a b
    pure (I.countB ok)
  | 1 => do
    let a ← I.lt "c" L0 L1
    let b ← I.lt "c" L2 L1
    let ok ← I.band "c" a b
    pure (I.countB ok)
  | 2 => do
    let a ← I.lt "c" L0 L2
    let b ← I.lt "c" L1 L2
    let ok ← I.band "c" a b
    pure (I.countB ok)
  | _ => pure I.nzero

/-- All cells k2 in [0, n) of the pair (k0, k1). -/
def loopK2 (I : Interp) (B : Nat → I.V) (k0 k1 : Nat) : Nat → I.M I.N
  | 0 => pure I.nzero
  | n + 1 => do
    let v2 ← I.weight "values" n
    let c ← cell I B v2 (task.label [k0, k1, n])
    let r ← loopK2 I B k0 k1 n
    pure (I.nadd c r)

/-- All pairs (k0, k1) with k1 in [0, n). -/
def loopK1 (I : Interp) (v0 : I.V) (k0 : Nat) : Nat → I.M I.N
  | 0 => pure I.nzero
  | n + 1 => do
    let v1 ← I.weight "values" n
    let B ← pairB I v0 v1
    let c ← loopK2 I B k0 n 1024
    let r ← loopK1 I v0 k0 n
    pure (I.nadd c r)

/-- The slices k0 in [0, n), computing only those in [a, a + len). -/
def loopK0 (I : Interp) (a len : Nat) : Nat → I.M I.N
  | 0 => pure I.nzero
  | n + 1 => do
    let c ← (if a ≤ n ∧ n < a + len then do
        let v0 ← I.weight "values" n
        loopK1 I v0 n 1024
      else pure I.nzero)
    let r ← loopK0 I a len n
    pure (I.nadd c r)

def D (plan : List Nat) : Checker := fun I => do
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
    loopK0 I (plan.getD 0 0) (plan.getD 1 0) 1024
  else
    I.fail

/-! ## Specifications of the blocks on the counting interpreter -/

theorem unit_spec {acc v : Q} {name : String} {j : Nat} {env : Env} {c c' : Cost} {r : Q} {t : Tensor ℚ}
    (ht : List.lookup name env.weights = some t)
    (h : (unit Interp.counting acc v name j).run env c = some (r, c')) :
    r.val = max (acc.val + v.val * t.get j) 0 := by
  simp only [unit, Interp.counting_bind, CostM.run_bind] at h
  split at h
  · rename_i d c1 hd
    obtain ⟨hdv, rfl⟩ := CostM.weight_run_get ht hd
    simp only [CostM.qmuladd, CostM.qmax, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    dsimp only
    rw [hdv]
  · cases h

theorem dot_spec {hf : Nat → Q} {name : String} {j : Nat} {env : Env} {c c' : Cost} {r : Q} {t : Tensor ℚ}
    (ht : List.lookup name env.weights = some t)
    (h : (dot Interp.counting hf name j).run env c = some (r, c')) :
    r.val = 0 + (hf 0).val * t.get (j * 4) + (hf 1).val * t.get (j * 4 + 1) +
      (hf 2).val * t.get (j * 4 + 2) + (hf 3).val * t.get (j * 4 + 3) := by
  simp only [dot, Interp.counting_bind, CostM.run_bind] at h
  split at h
  · rename_i m0 c1 h0
    obtain ⟨e0, rfl⟩ := CostM.weight_run_get ht h0
    split at h
    · rename_i m1 c1 h1
      obtain ⟨e1, rfl⟩ := CostM.weight_run_get ht h1
      split at h
      · rename_i m2 c1 h2
        obtain ⟨e2, rfl⟩ := CostM.weight_run_get ht h2
        split at h
        · rename_i m3 c1 h3
          obtain ⟨e3, rfl⟩ := CostM.weight_run_get ht h3
          simp only [CostM.qmuladd, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          dsimp only
          rw [e0, e1, e2, e3]
        · cases h
      · cases h
    · cases h
  · cases h

end Candidate.Cell
