import Candidate.Count

/-! # Soundness of the box checker `Candidate.BoxChk.D` -/

namespace Candidate.Sound

open CompactCheck Candidate.BoxChk Candidate.Affine Candidate.Run Candidate.Cells Candidate.Count
  Protected.N_rnn_2nd_argmax3_real_k1024_s0

theorem space_eq : task.space = [task.bins, task.bins, task.bins] := rfl

theorem mem_length {x : Input} (hx : x ∈ allInputs [task.bins, task.bins, task.bins]) : x.length = 3 := by
  have := List.Forall₂.length_eq (mem_allInputs.mp hx)
  simpa using this

/-- A box the test passes, with a label, has at least its volume of right cells. -/
theorem vol_le_cnt {w : Weights ℚ} {tA tR tC : Tensor ℚ}
    (hA : List.lookup "input" w = some tA) (hR : List.lookup "recurrent" w = some tR)
    (hC : List.lookup "readout" w = some tC)
    (sA : tA.shape = [4]) (nA : tA.data.size = 4) (sR : tR.shape = [4, 4]) (nR : tR.data.size = 16)
    (sC : tC.shape = [3, 4]) (nC : tC.data.size = 12) {net : Net Q}
    (hnet : netVals net = netOf tA.get tR.get tC.get) (cert : Cert) :
    ∀ (b : BoxChk.Box) (l : Nat) (c c' : Cost), boxLabel task.bins b = some l →
      (testBox Interp.counting net b l).run ⟨w, cert⟩ c = some (true, c') →
      b.vol ≤ cnt (⟨w, cert⟩ : Env).weights task.space b := by
  intro b l c c' hl e
  obtain ⟨lo, hi, ht, hT⟩ := testBox_run e
  rw [hnet] at hT
  have ht' : binTables w = some (lo, hi) := ht
  have hcell : ∀ x : Input, x.length = 3 → inBox b x = true → CellRight graph w task x :=
    fun x hx3 hin => box_cellRight hA hR hC sA nA sR nR sC nC ht' hl hT.symm hx3 hin
  obtain ⟨⟨a0p, a0b, b0K, a1p, a1b, b1K, a2p, a2b, b2K⟩, -⟩ := boxLabel_spec hl
  show b.vol ≤ cnt w task.space b
  unfold cnt
  rw [space_eq, vol_eq_countP (K := task.bins) a0b.le b0K.le a1b.le b1K.le a2b.le b2K.le]
  apply List.countP_mono_left
  intro x hx hin
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hin, hcell x (mem_length hx) hin⟩

/-- The run of the checker after its reads: what the recursion certifies is at most the number of right
    cells. Stated for every list of weights and reads, so that the kernel never evaluates the run. -/
theorem run_le {w : Weights ℚ} {tA tR tC : Tensor ℚ}
    (hA : List.lookup "input" w = some tA) (hR : List.lookup "recurrent" w = some tR)
    (hC : List.lookup "readout" w = some tC)
    (sA : tA.shape = [4]) (nA : tA.data.size = 4) (sR : tR.shape = [4, 4]) (nR : tR.data.size = 16)
    (sC : tC.shape = [3, 4]) (nC : tC.data.size = 12) (cert : Cert) {net : Net Q}
    {P : Params} {K fuel : Nat} {b : BoxChk.Box} {f : Bool} {c3 cost : Cost} {n : Nat}
    (h : (go Interp.counting net P K fuel b f).run ⟨w, cert⟩ c3 = some (n, cost))
    (hK : K = task.bins) (hnet : netVals net = netOf tA.get tR.get tC.get) :
    n ≤ numCellsRight graph w task := by
  subst hK
  have hgo := go_le net P task.bins ⟨w, cert⟩ task.space
    (vol_le_cnt hA hR hC sA nA sR nR sC nC hnet cert) fuel b f c3 cost n h
  have hf : cond f 0 (cnt (⟨w, cert⟩ : Env).weights task.space b) ≤
      cnt (⟨w, cert⟩ : Env).weights task.space b := by
    cases f <;> simp
  unfold numCellsRight
  refine (hgo.trans hf).trans ?_
  show cnt w task.space _ ≤ _
  unfold cnt
  apply List.countP_mono_left
  intro x _ hx
  simp only [Bool.and_eq_true] at hx
  exact hx.2

/-- **Soundness**: for every plan, every weight list with a right table of cut-point bounds, and every
    certificate, the count the checker returns bounds the probability of a correct answer. -/
theorem D_sound : ∀ (p : List Nat) (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    QuantileBounds task.bins w →
    CostM.exec (D p Interp.counting) ⟨w, c⟩ = some (n, cost) → CellsBound n graph w task := by
  intro p w c n cost hq h
  apply cellsBound_of_le hq
  rw [CostM.exec, D] at h
  simp only [Interp.counting_bind, CostM.run_bind, CostM.weightShape, CostM.weightSize] at h
  cases hA : List.lookup "input" w with
  | none => simp [hA] at h
  | some tA =>
  cases hR : List.lookup "recurrent" w with
  | none => simp [hA, hR] at h
  | some tR =>
  cases hC : List.lookup "readout" w with
  | none => simp [hA, hR, hC] at h
  | some tC =>
  cases hlo : List.lookup "bin_lo" w with
  | none => simp [hA, hR, hC, hlo] at h
  | some tlo =>
  cases hhi : List.lookup "bin_hi" w with
  | none => simp [hA, hR, hC, hlo, hhi] at h
  | some thi =>
  simp only [hA, hR, hC, hlo, hhi] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨sA, sR⟩, sC⟩, nA⟩, nR⟩, nC⟩, -⟩, -⟩ := hcond
    simp only [CostM.run_bind] at h
    cases e1 : (readRow Interp.counting "input" 0 4).run ⟨w, c⟩ [] with
    | none => simp only [e1] at h; cases h
    | some ac1 =>
    obtain ⟨a, c1⟩ := ac1
    simp only [e1] at h
    cases e2 : (readRows Interp.counting "recurrent" 4 0 4).run ⟨w, c⟩ c1 with
    | none => simp only [e2] at h; cases h
    | some Rc2 =>
    obtain ⟨R, c2⟩ := Rc2
    simp only [e2] at h
    cases e3 : (readRows Interp.counting "readout" 4 0 3).run ⟨w, c⟩ c2 with
    | none => simp only [e3] at h; cases h
    | some roc3 =>
    obtain ⟨ro, c3⟩ := roc3
    simp only [e3] at h
    have ha := readRow_run "input" tA (env := ⟨w, c⟩) hA 4 0 _ _ a e1
    have hR' := readRows_run "recurrent" tR (env := ⟨w, c⟩) hR 4 4 0 _ _ R e2
    have hro := readRows_run "readout" tC (env := ⟨w, c⟩) hC 4 3 0 _ _ ro e3
    refine run_le hA hR hC sA nA sR nR sC nC c h rfl ?_
    simp only [netVals, ha, hR', hro]
    rfl
  · simp [CostM.fail] at h

end Candidate.Sound
