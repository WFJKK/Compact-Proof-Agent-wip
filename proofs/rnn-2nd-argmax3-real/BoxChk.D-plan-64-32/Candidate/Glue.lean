import Candidate.Closed

/-! # The closed form on the specification's weights: `semGraphIn graph (realWeights w) (numbersTensor #[x0,x1,x2])`. -/

namespace Candidate.Glue

open CompactCheck Protected.N_rnn_2nd_argmax3_real_k1024_s0 Candidate.Sem Candidate.Closed

local notation "toR" => (fun q : ℚ => (q : ℝ))

theorem tensor4 (t : Tensor ℚ) (hs : t.shape = [4]) (hn : t.data.size = 4) :
    t.map toR = tensorA (fun i => ((t.get i : ℚ) : ℝ)) := by
  obtain ⟨s, d⟩ := t
  subst hs
  rcases d with ⟨l⟩
  simp at hn
  match l, hn with
  | [p, q, r, s], _ => first | rfl | simp [tensorA, Tensor.map, Tensor.get]

theorem tensor16 (t : Tensor ℚ) (hs : t.shape = [4, 4]) (hn : t.data.size = 16) :
    t.map toR = tensorR (fun i => ((t.get i : ℚ) : ℝ)) := by
  obtain ⟨s, d⟩ := t
  subst hs
  rcases d with ⟨l⟩
  simp at hn
  match l, hn with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => first | rfl | simp [tensorR, Tensor.map, Tensor.get]

theorem tensor12 (t : Tensor ℚ) (hs : t.shape = [3, 4]) (hn : t.data.size = 12) :
    t.map toR = tensorC (fun i => ((t.get i : ℚ) : ℝ)) := by
  obtain ⟨s, d⟩ := t
  subst hs
  rcases d with ⟨l⟩
  simp at hn
  match l, hn with
  | [_, _, _, _, _, _, _, _, _, _, _, _], _ => first | rfl | simp [tensorC, Tensor.map, Tensor.get]

/-- The network's output on `(x0, x1, x2)`, for every weight list with tensors of the architecture's shapes. -/
theorem semGraphIn_real (w : Weights ℚ) (tA tR tC : Tensor ℚ)
    (hA : List.lookup "input" w = some tA) (hR : List.lookup "recurrent" w = some tR)
    (hC : List.lookup "readout" w = some tC)
    (sA : tA.shape = [4]) (nA : tA.data.size = 4) (sR : tR.shape = [4, 4]) (nR : tR.data.size = 16)
    (sC : tC.shape = [3, 4]) (nC : tC.data.size = 12) (x0 x1 x2 : ℝ) :
    semGraphIn graph (realWeights w) (numbersTensor #[x0, x1, x2]) =
      some ⟨[1, 3], #[logit (fun i => ((tA.get i : ℚ) : ℝ)) (fun i => ((tR.get i : ℚ) : ℝ)) (fun i => ((tC.get i : ℚ) : ℝ)) x0 x1 x2 0,
        logit (fun i => ((tA.get i : ℚ) : ℝ)) (fun i => ((tR.get i : ℚ) : ℝ)) (fun i => ((tC.get i : ℚ) : ℝ)) x0 x1 x2 1,
        logit (fun i => ((tA.get i : ℚ) : ℝ)) (fun i => ((tR.get i : ℚ) : ℝ)) (fun i => ((tC.get i : ℚ) : ℝ)) x0 x1 x2 2]⟩ := by
  have e : numbersTensor #[x0, x1, x2] = (⟨[1, 3, 1], #[x0, x1, x2]⟩ : Tensor ℝ) := rfl
  have hw : ∀ n ∈ paramNames graph.nodes, List.lookup n (realWeights w) =
      List.lookup n (canonW (fun i => ((tA.get i : ℚ) : ℝ)) (fun i => ((tR.get i : ℚ) : ℝ)) (fun i => ((tC.get i : ℚ) : ℝ))) := by
    rw [graph_paramNames]
    intro n hn
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · rw [lookup_realWeights, hA]
      simp [canonW, tensor4 tA sA nA]
    · rw [lookup_realWeights, hR]
      simp [canonW, List.lookup, tensor16 tR sR nR]
    · rw [lookup_realWeights, hC]
      simp [canonW, List.lookup, tensor12 tC sC nC]
  rw [e, semGraphIn_eqK, semGraphInK_congr graph (realWeights w) _ _ graph_simple hw, ← semGraphIn_eqK, closedForm]

end Candidate.Glue
