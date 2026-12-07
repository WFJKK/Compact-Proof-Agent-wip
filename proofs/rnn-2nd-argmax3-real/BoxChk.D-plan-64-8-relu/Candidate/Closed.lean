import Candidate.Sem
import Candidate.Transfer

/-!
# The closed form of the network's output, for every carrier

The graph is evaluated once on the syntax type `E` in the kernel (`closedFormE`, `decide +kernel`), and the
result is transferred to every `α` through `E.eval` (Candidate/Transfer.lean).
-/

namespace Candidate.Closed

open CompactCheck Protected.N_rnn_2nd_argmax3_real_k1024_s0 Candidate.Sem Candidate.Transfer

inductive E where
  | var : Nat → Nat → E
  | zero | one
  | add : E → E → E
  | mul : E → E → E
  | neg : E → E
  | mx : E → E → E
  | ex : E → E
  | dv : E → E → E
deriving DecidableEq

instance : Zero E := ⟨E.zero⟩
instance : One E := ⟨E.one⟩
instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩
instance : Max E := ⟨E.mx⟩
instance : ExpDiv E := ⟨E.ex, E.dv⟩

instance : DecidableEq (Tensor E) := fun s t =>
  decidable_of_iff (s.shape = t.shape ∧ s.data = t.data) (by cases s; cases t; simp)

section
variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α] [ExpDiv α] [Max α]

def E.eval (env : Nat → Nat → α) : E → α
  | .var f i => env f i
  | .zero => 0
  | .one => 1
  | .add a b => E.eval env a + E.eval env b
  | .mul a b => E.eval env a * E.eval env b
  | .neg a => -E.eval env a
  | .mx a b => max (E.eval env a) (E.eval env b)
  | .ex a => ExpDiv.exp (E.eval env a)
  | .dv a b => ExpDiv.div (E.eval env a) (E.eval env b)

end

def aE (i : Nat) : E := E.var 0 i
def rE (i : Nat) : E := E.var 1 i
def cE (i : Nat) : E := E.var 2 i
def xE (k : Nat) : E := E.var 3 k

theorem closedFormE :
    semGraphInK graph (canonW aE rE cE) ⟨[1, 3, 1], #[xE 0, xE 1, xE 2]⟩ =
      some ⟨[1, 3], #[logit aE rE cE (xE 0) (xE 1) (xE 2) 0, logit aE rE cE (xE 0) (xE 1) (xE 2) 1,
        logit aE rE cE (xE 0) (xE 1) (xE 2) 2]⟩ := by
  decide +kernel

theorem graph_opOk' : graph.nodes.all opOk = true := by rfl
theorem graph_opOk : ∀ op ∈ graph.nodes, opOk op = true := List.all_eq_true.mp graph_opOk'

section
variable {α : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α] [ExpDiv α] [Max α]

/-- The environment that reads the variables of `aE`, `rE`, `cE`, `xE`. -/
def envOf (a r c : Nat → α) (x0 x1 x2 : α) : Nat → Nat → α
  | 0, i => a i
  | 1, i => r i
  | 2, i => c i
  | _, i => if i = 0 then x0 else if i = 1 then x1 else x2

variable (env : Nat → Nat → α)

theorem ev_dot4 (h w : Nat → E) (off : Nat) :
    E.eval env (dot4 h w off) = dot4 (fun i => E.eval env (h i)) (fun i => E.eval env (w i)) off := rfl
theorem ev_max (p q : E) : E.eval env (max p q) = max (E.eval env p) (E.eval env q) := rfl
theorem ev_add (p q : E) : E.eval env (p + q) = E.eval env p + E.eval env q := rfl
theorem ev_mul (p q : E) : E.eval env (p * q) = E.eval env p * E.eval env q := rfl
theorem ev_zero : E.eval env (0 : E) = 0 := rfl

theorem ev_h1 (a' : Nat → E) (x : E) (u : Nat) :
    E.eval env (h1 a' x u) = h1 (fun i => E.eval env (a' i)) (E.eval env x) u := rfl

theorem ev_h2 (a' r' : Nat → E) (x0 x1 : E) (u : Nat) :
    E.eval env (h2 a' r' x0 x1 u) = h2 (fun i => E.eval env (a' i)) (fun i => E.eval env (r' i)) (E.eval env x0) (E.eval env x1) u := by
  simp only [h2, ev_max, ev_add, ev_mul, ev_zero, ev_dot4, ev_h1]

theorem ev_h3 (a' r' : Nat → E) (x0 x1 x2 : E) (u : Nat) :
    E.eval env (h3 a' r' x0 x1 x2 u) = h3 (fun i => E.eval env (a' i)) (fun i => E.eval env (r' i)) (E.eval env x0) (E.eval env x1) (E.eval env x2) u := by
  simp only [h3, ev_max, ev_add, ev_mul, ev_zero, ev_dot4, ev_h2]

theorem ev_logit (a' r' c' : Nat → E) (x0 x1 x2 : E) (j : Nat) :
    E.eval env (logit a' r' c' x0 x1 x2 j) = logit (fun i => E.eval env (a' i)) (fun i => E.eval env (r' i)) (fun i => E.eval env (c' i)) (E.eval env x0) (E.eval env x1) (E.eval env x2) j := by
  simp only [logit, ev_dot4, ev_h3]

/-- **The closed form**: the network's output on `(x0, x1, x2)` with the canonical weights. -/
theorem closedForm (a r c : Nat → α) (x0 x1 x2 : α) :
    semGraphIn graph (canonW a r c) ⟨[1, 3, 1], #[x0, x1, x2]⟩ =
      some ⟨[1, 3], #[logit a r c x0 x1 x2 0, logit a r c x0 x1 x2 1, logit a r c x0 x1 x2 2]⟩ := by
  let ev : E → α := E.eval (envOf a r c x0 x1 x2)
  have h0 : ev 0 = 0 := rfl
  have hadd : ∀ p q : E, ev (p + q) = ev p + ev q := fun _ _ => rfl
  have hmul : ∀ p q : E, ev (p * q) = ev p * ev q := fun _ _ => rfl
  have hmax : ∀ p q : E, ev (max p q) = max (ev p) (ev q) := fun _ _ => rfl
  have hw : canonW a r c = (canonW aE rE cE).map fun p => (p.1, p.2.map ev) := by
    simp [canonW, tensorA, tensorR, tensorC, Tensor.map, aE, rE, cE, ev, E.eval, envOf]
  have hx : (⟨[1, 3, 1], #[x0, x1, x2]⟩ : Tensor α) = (⟨[1, 3, 1], #[xE 0, xE 1, xE 2]⟩ : Tensor E).map ev := by
    simp [Tensor.map, xE, ev, E.eval, envOf]
  rw [hw, hx, semGraphIn_map ev h0 hadd hmul hmax graph _ _ graph_opOk, semGraphIn_eqK, closedFormE]
  simp only [Option.map_some, Tensor.map_mk, List.map_toArray, List.map_cons, List.map_nil, ev, ev_logit]
  rfl

end

end Candidate.Closed
