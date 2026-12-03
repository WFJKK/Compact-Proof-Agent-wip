import Protected.N_rnn_2nd_argmax3_real_k1024_s0
import CompactCheck.SpecReal
import CompactCheck.SemanticsKernel
import CompactCheck.Soundness

/-!
# Evaluation commutes with the semantics

For a map `ev : β → α` that respects `0`, `+`, `*` and `max`, the semantics of the operations the network uses
(input, index, param, binary add/mul, relu, transpose, matmul) on tensors mapped by `ev` is the mapped semantics.
With `β` a syntax type evaluated in the kernel, this transfers a kernel-checked closed form to every `α`.
-/

set_option linter.unusedSectionVars false

namespace Candidate.Transfer

open CompactCheck

section
variable {α β : Type} [Zero α] [One α] [Add α] [Mul α] [Neg α] [ExpDiv α] [Max α]
  [Zero β] [One β] [Add β] [Mul β] [Neg β] [ExpDiv β] [Max β]
  (ev : β → α) (h0 : ev 0 = 0) (hadd : ∀ a b, ev (a + b) = ev a + ev b)
  (hmul : ∀ a b, ev (a * b) = ev a * ev b) (hmax : ∀ a b, ev (max a b) = max (ev a) (ev b))

@[simp] theorem map_data (t : Tensor β) : (t.map ev).data = t.data.map ev := rfl

theorem map_wellFormed (t : Tensor β) : (t.map ev).wellFormed = t.wellFormed := by
  simp [Tensor.wellFormed, Tensor.map]

include h0 in
theorem map_get (t : Tensor β) (i : Nat) : (t.map ev).get i = ev (t.get i) := by
  simp only [Tensor.get, Tensor.map, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases t.data[i]? <;> simp [h0]

include h0 in
theorem map_entry (t : Tensor β) (i : List Nat) : (t.map ev).entry i = ev (t.entry i) := by
  simp only [Tensor.entry, map_get ev h0]
  rfl

include h0 in
theorem entry_mk_map (s : List Nat) (d : Array β) (i : List Nat) :
    Tensor.entry ⟨s, d.map ev⟩ i = ev (Tensor.entry ⟨s, d⟩ i) :=
  map_entry ev h0 ⟨s, d⟩ i

theorem map_ofFn (s : List Nat) (f : List Nat → β) :
    (Tensor.ofFn s f).map ev = Tensor.ofFn s (fun i => ev (f i)) := by
  simp [Tensor.ofFn, Tensor.map, Array.map_map, Function.comp_def]

theorem ofFn_data_map (s : List Nat) (f : List Nat → β) :
    ((Tensor.ofFn s f).data).map ev = (Tensor.ofFn s (fun i => ev (f i))).data := by
  simp [Tensor.ofFn, Array.map_map, Function.comp_def]

include h0 hadd in
theorem ev_sum (l : List β) : ev l.sum = (l.map ev).sum := by
  induction l with
  | nil => simp [h0]
  | cons a l ih => simp [hadd, ih]

include h0 in
theorem indexOp_map (t : Tensor β) (items : List IndexItem) :
    indexOp (t.map ev) items = (indexOp t items).map (Tensor.map ev) := by
  simp only [indexOp, Tensor.map_shape', map_wellFormed]
  split_ifs <;> first | contradiction | simp [map_ofFn, map_entry ev h0]

include h0 in
theorem transposeOp_map (t : Tensor β) : transposeOp (t.map ev) = (transposeOp t).map (Tensor.map ev) := by
  obtain ⟨s, d⟩ := t
  rcases s with _ | ⟨m, _ | ⟨n, _ | ⟨k, rest⟩⟩⟩
  · rfl
  · rfl
  · simp only [transposeOp, Tensor.map_mk, Tensor.wellFormed]
    split_ifs with h1 <;> simp_all [map_ofFn, entry_mk_map ev h0]
  · rfl

include h0 in
theorem broadcastOp_map (f : β → β → β) (f' : α → α → α) (hf : ∀ a b, ev (f a b) = f' (ev a) (ev b))
    (a b : Tensor β) : broadcastOp f' (a.map ev) (b.map ev) = (broadcastOp f a b).map (Tensor.map ev) := by
  simp only [broadcastOp, Tensor.map_shape', map_wellFormed]
  split_ifs
  · simp [Option.map_map, Function.comp_def, map_ofFn, map_entry ev h0, hf]
  · rfl

include h0 hadd hmul in
theorem matmulOp_map (a b : Tensor β) : matmulOp (a.map ev) (b.map ev) = (matmulOp a b).map (Tensor.map ev) := by
  simp only [matmulOp, Tensor.map_shape', map_wellFormed]
  split_ifs
  · rfl
  · simp only [Option.map_map, Function.comp_def, map_data, Tensor.map_mk, entry_mk_map ev h0]
    congr 1
    funext p
    congr 1
    rw [ofFn_data_map]
    apply congrArg Tensor.data
    apply congrArg (Tensor.ofFn _)
    funext i
    rw [ev_sum ev h0 hadd, List.map_map]
    simp only [Function.comp_def, hmul]

include h0 hadd hmul hmax in
theorem relu_map (t : Tensor β) :
    (t.map ev).map (fun v => max v 0) = (t.map (fun v => max v 0)).map ev := by
  simp [Tensor.map, Array.map_map, Function.comp_def, hmax, h0]

/-- The operations of the graph, with binary ops limited to `add` and `mul`. -/
def opOk : Op → Bool
  | .input => true
  | .index _ _ => true
  | .param _ => true
  | .binary .add _ _ => true
  | .binary .mul _ _ => true
  | .relu _ => true
  | .transpose _ => true
  | .matmul _ _ => true
  | _ => false

theorem lookup_map (n : String) (w : Weights β) :
    List.lookup n (w.map fun p => (p.1, p.2.map ev)) = (List.lookup n w).map (Tensor.map ev) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨m, t⟩ := p
    simp only [List.map_cons, List.lookup]
    split <;> simp_all

include h0 hadd hmul hmax in
theorem semOpIn_map (g : Graph) (w : Weights β) (inp : Tensor β) (vals : Array (Tensor β)) (op : Op)
    (hs : opOk op = true) :
    semOpIn g (w.map fun p => (p.1, p.2.map ev)) (inp.map ev) (vals.map (Tensor.map ev)) op =
      (semOpIn g w inp vals op).map (Tensor.map ev) := by
  cases op with
  | input => rfl
  | param n => simp only [semOpIn, semOp, lookup_map]
  | index a items =>
    simp only [semOpIn, semOp, Array.getElem?_map]
    cases vals[a]? <;> simp [indexOp_map ev h0]
  | relu a =>
    simp only [semOpIn, semOp, Array.getElem?_map]
    cases vals[a]? <;> simp [relu_map ev h0 hadd hmul hmax]
  | transpose a =>
    simp only [semOpIn, semOp, Array.getElem?_map]
    cases vals[a]? <;> simp [transposeOp_map ev h0]
  | matmul a b =>
    simp only [semOpIn, semOp, Array.getElem?_map]
    cases vals[a]? <;> cases vals[b]? <;> simp [matmulOp_map ev h0 hadd hmul]
  | binary f a b =>
    cases f with
    | add =>
      simp only [semOpIn, semOp, Array.getElem?_map]
      cases vals[a]? <;> cases vals[b]? <;>
        simp [broadcastOp_map ev h0 (BinOp.apply .add) (BinOp.apply .add) (fun x y => hadd x y)]
    | mul =>
      simp only [semOpIn, semOp, Array.getElem?_map]
      cases vals[a]? <;> cases vals[b]? <;>
        simp [broadcastOp_map ev h0 (BinOp.apply .mul) (BinOp.apply .mul) (fun x y => hmul x y)]
    | sub => simp [opOk] at hs
  | _ => simp [opOk] at hs

include h0 hadd hmul hmax in
theorem semOpsIn_map (g : Graph) (w : Weights β) (inp : Tensor β) :
    ∀ (ops : List Op) (vals : Array (Tensor β)), (∀ op ∈ ops, opOk op = true) →
      semOpsIn g (w.map fun p => (p.1, p.2.map ev)) (inp.map ev) ops (vals.map (Tensor.map ev)) =
        (semOpsIn g w inp ops vals).map (Array.map (Tensor.map ev))
  | [], vals, _ => rfl
  | op :: ops, vals, hs => by
    simp only [semOpsIn, semOpIn_map ev h0 hadd hmul hmax g w inp vals op (hs op (List.mem_cons_self ..))]
    cases semOpIn g w inp vals op with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      rw [← Array.map_push]
      exact semOpsIn_map g w inp ops (vals.push v) (fun o ho => hs o (List.mem_cons_of_mem _ ho))

include h0 hadd hmul hmax in
theorem semGraphIn_map (g : Graph) (w : Weights β) (inp : Tensor β) (hs : ∀ op ∈ g.nodes, opOk op = true) :
    semGraphIn g (w.map fun p => (p.1, p.2.map ev)) (inp.map ev) = (semGraphIn g w inp).map (Tensor.map ev) := by
  simp only [semGraphIn]
  have h := semOpsIn_map ev h0 hadd hmul hmax g w inp g.nodes #[] hs
  simp only [Array.map_empty] at h
  rw [h]
  cases semOpsIn g w inp g.nodes #[] with
  | none => rfl
  | some vals => simp [Array.getElem?_map]

end

end Candidate.Transfer
