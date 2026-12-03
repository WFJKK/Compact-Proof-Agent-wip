import Protected.N_rnn_2nd_argmax3_real_k1024_s0
import CompactCheck.SpecReal
import CompactCheck.SemanticsKernel
import CompactCheck.Soundness

/-!
# The closed form of the network's computation

`semGraphIn graph (realWeights w) (numbersTensor #[x0, x1, x2])` is `some ⟨[1, 3], #[logit 0, logit 1, logit 2]⟩`
with the logits written through `h1`, `h2`, `h3` (the three hidden states) and `dot4`, for every weight list
whose `input`, `recurrent` and `readout` tensors have the shapes of the architecture.
-/

namespace Candidate.Sem

open CompactCheck Protected.N_rnn_2nd_argmax3_real_k1024_s0

section
variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α] [ExpDiv α] [Max α]

def semOpInK (g : Graph) (w : Weights α) (inp : Tensor α) (vals : Array (Tensor α)) : Op → Option (Tensor α)
  | .input => some inp
  | op => semOpK g w [] vals op

theorem semOpIn_eqK (g : Graph) (w : Weights α) (inp : Tensor α) (vals : Array (Tensor α)) (op : Op) :
    semOpIn g w inp vals op = semOpInK g w inp vals op := by
  cases op <;> simp only [semOpIn, semOpInK, semOp_eqK]

def semOpsInK (g : Graph) (w : Weights α) (inp : Tensor α) : List Op → Array (Tensor α) → Option (Array (Tensor α))
  | [], vals => some vals
  | op :: ops, vals =>
    match semOpInK g w inp vals op with
    | some v => semOpsInK g w inp ops (vals.push v)
    | none => none

theorem semOpsIn_eqK (g : Graph) (w : Weights α) (inp : Tensor α) :
    ∀ (ops : List Op) (vals : Array (Tensor α)), semOpsIn g w inp ops vals = semOpsInK g w inp ops vals
  | [], vals => by simp only [semOpsIn, semOpsInK]
  | op :: ops, vals => by
    simp only [semOpsIn, semOpsInK, semOpIn_eqK]
    cases semOpInK g w inp vals op with
    | none => rfl
    | some v => exact semOpsIn_eqK g w inp ops (vals.push v)

def semGraphInK (g : Graph) (w : Weights α) (inp : Tensor α) : Option (Tensor α) :=
  match semOpsInK g w inp g.nodes #[] with
  | some vals => vals[g.output]?
  | none => none

theorem semGraphIn_eqK (g : Graph) (w : Weights α) (inp : Tensor α) : semGraphIn g w inp = semGraphInK g w inp := by
  simp only [semGraphIn, semGraphInK, semOpsIn_eqK]
  cases hx : semOpsInK g w inp g.nodes #[] <;> rfl

/-! ## The operations only look at the weights through `param` -/

/-- The operations whose semantics reads the weights only through `.param`. -/
def simpleOp : Op → Bool
  | .input => true
  | .index _ _ => true
  | .param _ => true
  | .binary _ _ _ => true
  | .relu _ => true
  | .transpose _ => true
  | .matmul _ _ => true
  | _ => false

def paramNames : List Op → List String
  | [] => []
  | .param n :: ops => n :: paramNames ops
  | _ :: ops => paramNames ops

theorem semOpInK_congr (g : Graph) (w w' : Weights α) (inp : Tensor α) (vals : Array (Tensor α)) (op : Op)
    (hs : simpleOp op = true) (hw : ∀ n, op = .param n → List.lookup n w = List.lookup n w') :
    semOpInK g w inp vals op = semOpInK g w' inp vals op := by
  cases op with
  | param n => simp only [semOpInK, semOpK, hw n rfl]
  | _ => first | rfl | exact absurd hs (by simp [simpleOp])

theorem semOpsInK_congr (g : Graph) (w w' : Weights α) (inp : Tensor α) :
    ∀ (ops : List Op) (vals : Array (Tensor α)), (∀ op ∈ ops, simpleOp op = true) →
      (∀ n ∈ paramNames ops, List.lookup n w = List.lookup n w') →
      semOpsInK g w inp ops vals = semOpsInK g w' inp ops vals
  | [], vals, _, _ => rfl
  | op :: ops, vals, hs, hw => by
    have h1 : semOpInK g w inp vals op = semOpInK g w' inp vals op := by
      apply semOpInK_congr g w w' inp vals op (hs op (List.mem_cons_self ..))
      intro n hn
      subst hn
      exact hw n (by simp [paramNames])
    simp only [semOpsInK, h1]
    cases semOpInK g w' inp vals op with
    | none => rfl
    | some v =>
      apply semOpsInK_congr g w w' inp ops (vals.push v) (fun o ho => hs o (List.mem_cons_of_mem _ ho))
      intro n hn
      apply hw
      cases op <;> simp [paramNames, hn]

theorem semGraphInK_congr (g : Graph) (w w' : Weights α) (inp : Tensor α)
    (hs : ∀ op ∈ g.nodes, simpleOp op = true)
    (hw : ∀ n ∈ paramNames g.nodes, List.lookup n w = List.lookup n w') :
    semGraphInK g w inp = semGraphInK g w' inp := by
  simp only [semGraphInK, semOpsInK_congr g w w' inp g.nodes #[] hs hw]

/-! ## The closed form -/

def dot4 (h : Nat → α) (w : Nat → α) (off : Nat) : α :=
  h 0 * w off + (h 1 * w (off + 1) + (h 2 * w (off + 2) + (h 3 * w (off + 3) + 0)))

def h1 (a : Nat → α) (x0 : α) (u : Nat) : α := max (x0 * a u) 0
def h2 (a r : Nat → α) (x0 x1 : α) (u : Nat) : α := max (x1 * a u + dot4 (h1 a x0) r (4 * u)) 0
def h3 (a r : Nat → α) (x0 x1 x2 : α) (u : Nat) : α := max (x2 * a u + dot4 (h2 a r x0 x1) r (4 * u)) 0
def logit (a r c : Nat → α) (x0 x1 x2 : α) (j : Nat) : α := dot4 (h3 a r x0 x1 x2) c (4 * j)

def tensorA (a : Nat → α) : Tensor α := ⟨[4], #[a 0, a 1, a 2, a 3]⟩
def tensorR (r : Nat → α) : Tensor α :=
  ⟨[4, 4], #[r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10, r 11, r 12, r 13, r 14, r 15]⟩
def tensorC (c : Nat → α) : Tensor α := ⟨[3, 4], #[c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11]⟩

def canonW (a r c : Nat → α) : Weights α := [("input", tensorA a), ("recurrent", tensorR r), ("readout", tensorC c)]

/- The closed form `semGraphInK graph (canonW a r c) ⟨[1,3,1], #[x0,x1,x2]⟩ = some ⟨[1,3], #[logit .. 0, .. 1, .. 2]⟩`
   is NOT provable by `with_unfolding_all rfl` in Meta (5 ops are fine, one more layer exceeds 3M heartbeats).
   Route: evaluate on the syntax type `E` in the kernel (`decide +kernel`, Candidate/Probe6.lean: 2 s for all
   21 ops) and transfer by an evaluation-commutes-with-the-semantics lemma. -/

end

theorem graph_simple' : graph.nodes.all simpleOp = true := by rfl

theorem graph_simple : ∀ op ∈ graph.nodes, simpleOp op = true := List.all_eq_true.mp graph_simple'

theorem graph_paramNames : paramNames graph.nodes = ["input", "recurrent", "readout"] := by rfl

end Candidate.Sem
