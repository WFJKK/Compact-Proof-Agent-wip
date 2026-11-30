import Protected.N_rnn_2nd_argmax3_k1024_s0
import CompactCheck.Soundness
import CompactCheck.CountedOps

namespace Candidate.Sem

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0

/-- the one-hot tensor of [k0,k1,k2] -/
def oh (k0 k1 k2 : Nat) : Tensor ℝ :=
  ⟨[1, 3, 1024], (Array.range 3072).map fun j =>
      if [k0, k1, k2].getD (j / 1024) 0 = j % 1024 then 1 else 0⟩

theorem oh_shape (k0 k1 k2 : Nat) : (oh k0 k1 k2).shape = [1, 3, 1024] := rfl

theorem oh_size (k0 k1 k2 : Nat) : (oh k0 k1 k2).data.size = 3072 := by
  simp only [oh, Array.size_map, Array.size_range]

theorem step1 (W : Weights ℝ) (k0 k1 k2 : Nat) (h0 : k0 < 1024) (h1 : k1 < 1024) (h2 : k2 < 1024) :
    semOp graph W [k0, k1, k2] #[] Op.input = some (oh k0 k1 k2) := by
  simp only [semOp, evalOp, oneHotInput, graph, oh]
  simp [h0, h1, h2]

theorem step2 (W : Weights ℝ) (dv : Array ℝ) (hv : List.lookup "values" W = some ⟨[1024, 1], dv⟩)
    (k0 k1 k2 : Nat) (vals : Array (Tensor ℝ)) :
    semOp graph W [k0, k1, k2] vals (Op.param "values") = some ⟨[1024, 1], dv⟩ := by
  simp only [semOp, hv]

theorem sum_ite_range (f : Nat → ℝ) (k : Nat) :
    ∀ n, ((List.range n).map fun t => (if k = t then (1:ℝ) else 0) * f t).sum =
      if k < n then f k else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_ite_range f k n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hkn : k = n
    · subst hkn; simp
    · have : k < n + 1 ↔ k < n := by omega
      simp [hkn, this]

theorem ravel_oh (r t : Nat) : ravel [1, 3, 1024] [0, r, t] = r * 1024 + t := by
  simp [ravel, strides, shapeSize]
  try omega

theorem oh_entry (k0 k1 k2 r t : Nat) (hr : r < 3) (ht : t < 1024) :
    (oh k0 k1 k2).entry [0, r, t] = if [k0, k1, k2].getD r 0 = t then 1 else 0 := by
  rw [Tensor.entry, oh_shape, ravel_oh, Tensor.get, Array.getD_eq_getD_getElem?]
  show ((Array.map (fun j => if [k0, k1, k2].getD (j / 1024) 0 = j % 1024 then (1:ℝ) else 0)
    (Array.range 3072))[r * 1024 + t]?).getD 0 = _
  rw [Array.getElem?_map, Array.getElem?_range, if_pos (by omega)]
  rw [Option.map_some, Option.getD_some]
  have e1 : (r * 1024 + t) / 1024 = r := by omega
  have e2 : (r * 1024 + t) % 1024 = t := by omega
  rw [e1, e2]

theorem val_entry (dv : Array ℝ) (t : Nat) :
    Tensor.entry (⟨[1024, 1], dv⟩ : Tensor ℝ) [t, 0] = dv[t]?.getD 0 := by
  simp [Tensor.entry, Tensor.get, ravel, strides, shapeSize]

theorem row_sum (k0 k1 k2 r k : Nat) (hr : r < 3) (hk : [k0, k1, k2].getD r 0 = k) (hk' : k < 1024)
    (dv : Array ℝ) :
    ((List.range 1024).map fun t =>
      (oh k0 k1 k2).entry [0, r, t] * Tensor.entry (⟨[1024, 1], dv⟩ : Tensor ℝ) [t, 0]).sum =
      dv[k]?.getD 0 := by
  rw [List.map_congr_left (fun t ht => by
    rw [oh_entry k0 k1 k2 r t hr (List.mem_range.mp ht), val_entry, hk])]
  rw [sum_ite_range (fun t => dv[t]?.getD 0) k 1024, if_pos hk']

theorem oh_eta (k0 k1 k2 : Nat) :
    ({ shape := [1, 3, 1024], data := (oh k0 k1 k2).data } : Tensor ℝ) = oh k0 k1 k2 := rfl

theorem step3 (W : Weights ℝ) (dv : Array ℝ) (hdv : dv.size = 1024)
    (k0 k1 k2 : Nat) (h0 : k0 < 1024) (h1 : k1 < 1024) (h2 : k2 < 1024) :
    semOp graph W [k0, k1, k2] #[oh k0 k1 k2, ⟨[1024, 1], dv⟩] (Op.matmul 0 1) =
      some ⟨[1, 3, 1], #[dv[k0]?.getD 0, dv[k1]?.getD 0, dv[k2]?.getD 0]⟩ := by
  simp only [semOp]
  have hr3 : Array.range 3 = #[0, 1, 2] := by rfl
  simp [matmulOp, Tensor.wellFormed, hdv, oh_shape, oh_size, matmulShape, padRow, padCol, keepDim, broadcastShape, shapeSize, Tensor.ofFn, hr3]
  simp [unravel, strides, broadcastIndex, shapeSize, oh_eta]
  exact ⟨row_sum k0 k1 k2 0 k0 (by omega) rfl h0 dv, row_sum k0 k1 k2 1 k1 (by omega) rfl h1 dv,
    row_sum k0 k1 k2 2 k2 (by omega) rfl h2 dv⟩

theorem semOps_cons_some {g : Graph} {w : Weights ℝ} {x : Input} {vals : Array (Tensor ℝ)} {op : Op}
    {ops : List Op} {v : Tensor ℝ} (h : semOp g w x vals op = some v) :
    semOps g w x (op :: ops) vals = semOps g w x ops (vals.push v) := by
  simp [semOps, h]

theorem hr1 : Array.range 1 = #[0] := by rfl
theorem hr3 : Array.range 3 = #[0, 1, 2] := by rfl
theorem hr4 : Array.range 4 = #[0, 1, 2, 3] := by rfl
theorem hr12 : Array.range 12 = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by rfl
theorem hr16 : Array.range 16 = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by rfl
theorem hl4 : List.range 4 = [0, 1, 2, 3] := by rfl

/-! ## The closed form -/

def dot4 (f g : Nat → ℝ) : ℝ := ((List.range 4).map fun t => f t * g t).sum

def H1 (di : Array ℝ) (v0 : ℝ) (j : Nat) : ℝ := max (v0 * di.getD j 0) 0

def H2 (di dr : Array ℝ) (v0 v1 : ℝ) (j : Nat) : ℝ :=
  max (v1 * di.getD j 0 + dot4 (H1 di v0) (fun t => dr.getD (j * 4 + t) 0)) 0

def H3 (di dr : Array ℝ) (v0 v1 v2 : ℝ) (j : Nat) : ℝ :=
  max (v2 * di.getD j 0 + dot4 (H2 di dr v0 v1) (fun t => dr.getD (j * 4 + t) 0)) 0

def Lg (di dr dro : Array ℝ) (v0 v1 v2 : ℝ) (m : Nat) : ℝ :=
  dot4 (H3 di dr v0 v1 v2) (fun t => dro.getD (m * 4 + t) 0)

def outT (di dr dro : Array ℝ) (v0 v1 v2 : ℝ) : Tensor ℝ :=
  ⟨[1, 3], #[Lg di dr dro v0 v1 v2 0, Lg di dr dro v0 v1 v2 1, Lg di dr dro v0 v1 v2 2]⟩

theorem sem_closed (W : Weights ℝ) (dv di dr dro : Array ℝ)
    (hv : List.lookup "values" W = some ⟨[1024, 1], dv⟩) (hdv : dv.size = 1024)
    (hi : List.lookup "input" W = some ⟨[4], di⟩) (hdi : di.size = 4)
    (hr : List.lookup "recurrent" W = some ⟨[4, 4], dr⟩) (hdr : dr.size = 16)
    (hro : List.lookup "readout" W = some ⟨[3, 4], dro⟩) (hdro : dro.size = 12)
    (k0 k1 k2 : Nat) (h0 : k0 < 1024) (h1 : k1 < 1024) (h2 : k2 < 1024) :
    semGraph graph W [k0, k1, k2] =
      some (outT di dr dro (dv[k0]?.getD 0) (dv[k1]?.getD 0) (dv[k2]?.getD 0)) := by
  rw [semGraph]
  have hn : graph.nodes = [Op.input, Op.param "values", Op.matmul 0 1] ++
      [Op.index 2 [IndexItem.all, IndexItem.one 0], Op.param "input",
      Op.binary BinOp.mul 3 4, Op.relu 5, Op.index 2 [IndexItem.all, IndexItem.one 1], Op.binary BinOp.mul 7 4,
      Op.param "recurrent", Op.transpose 9, Op.matmul 6 10, Op.binary BinOp.add 8 11, Op.relu 12,
      Op.index 2 [IndexItem.all, IndexItem.one 2], Op.binary BinOp.mul 14 4, Op.transpose 9, Op.matmul 13 16,
      Op.binary BinOp.add 15 17, Op.relu 18, Op.param "readout", Op.transpose 20, Op.matmul 19 21] := rfl
  have ho : graph.output = 22 := rfl
  rw [hn, ho, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    semOps_cons_some (step1 W k0 k1 k2 h0 h1 h2), semOps_cons_some (step2 W dv hv k0 k1 k2 _),
    show (#[].push (oh k0 k1 k2)).push (⟨[1024, 1], dv⟩ : Tensor ℝ) = #[oh k0 k1 k2, ⟨[1024, 1], dv⟩] from rfl,
    semOps_cons_some (step3 W dv hdv k0 k1 k2 h0 h1 h2)]
  simp [semOps, semOp, hi, hr, hro, indexOp, Tensor.wellFormed, shapeSize, IndexItem.fits, IndexItem.dims,
    Tensor.ofFn, hr1, hr3, hr4, hr12, hr16, hl4, unravel, strides, sourceIndex, Tensor.entry, ravel, Tensor.get,
    broadcastOp, broadcastShape, broadcastIndex, BinOp.apply, hdi, hdr, hdro, Tensor.map,
    matmulOp, matmulShape, padRow, padCol, keepDim, transposeOp, outT, Lg, H3, H2, H1, dot4]

end Candidate.Sem
