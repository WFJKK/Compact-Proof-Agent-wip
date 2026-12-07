import Candidate.Affine

/-! # What the checker's helpers compute under the counting interpreter: the pure rational values -/

namespace Candidate.Run

open CompactCheck Candidate.BoxChk Candidate.Affine

def vals (F : AF Q) : AF ℚ := ⟨F.c0.val, F.c1.val, F.c2.val, F.elo.val, F.ehi.val⟩
def lift (F : AF ℚ) : AF Q := ⟨⟨F.c0⟩, ⟨F.c1⟩, ⟨F.c2⟩, ⟨F.elo⟩, ⟨F.ehi⟩⟩
def bvals (bb : BB Q) : BB ℚ := ⟨bb.L0.val, bb.U0.val, bb.L1.val, bb.U1.val, bb.L2.val, bb.U2.val⟩
def netVals (net : Net Q) : Net ℚ := ⟨net.a.map Q.val, net.R.map (List.map Q.val), net.ro.map (List.map Q.val)⟩
def bbOf (lo hi : Array ℚ) (b : BoxChk.Box) : BB ℚ :=
  ⟨lo.getD (b.a0 - 1) 0, hi.getD (b.b0 - 1) 0, lo.getD (b.a1 - 1) 0, hi.getD (b.b1 - 1) 0,
    lo.getD (b.a2 - 1) 0, hi.getD (b.b2 - 1) 0⟩

@[simp] theorem vals_lift (F : AF ℚ) : vals (lift F) = F := rfl
@[simp] theorem lift_vals (F : AF Q) : lift (vals F) = F := rfl
@[simp] theorem vals_zeroAF : vals (zeroAF Interp.counting) = zeroQ := rfl

theorem vals_inpAF (p : Nat) (a : Q) : vals (inpAF Interp.counting p a) = inpAFQ p a.val := by
  simp only [vals, inpAF, inpAFQ]
  split_ifs <;> rfl

theorem getD_map_val : ∀ (L : List (List Q)) (l : Nat),
    (L.getD l []).map Q.val = (L.map (List.map Q.val)).getD l []
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: L, l + 1 => getD_map_val L l

/-! ## Straight-line helpers -/

theorem addScaled_run (acc : AF Q) (r : Q) (F : AF Q) (env : Env) (c : Cost) :
    ∃ c', (addScaled Interp.counting acc r F).run env c =
      some (lift (addScaledQ (vals acc) r.val (vals F)), c') := by
  simp only [addScaled, Interp.counting_bind, Interp.counting_pure, Interp.counting_muladd,
    Interp.counting_min, Interp.counting_max, Interp.counting_add, Interp.counting_zero, CostM.run_bind,
    CostM.run_pure, CostM.qmuladd, CostM.qmin, CostM.qmax, CostM.qadd, addScaledQ, vals, lift]
  exact ⟨_, rfl⟩

theorem rangeAF_run (bb : BB Q) (F : AF Q) (env : Env) (c : Cost) :
    ∃ c', (rangeAF Interp.counting bb F).run env c =
      some ((⟨rangeLoQ (bvals bb) (vals F)⟩, ⟨rangeHiQ (bvals bb) (vals F)⟩), c') := by
  simp only [rangeAF, Interp.counting_bind, Interp.counting_pure, Interp.counting_muladd,
    Interp.counting_min, Interp.counting_max, Interp.counting_add, Interp.counting_zero, CostM.run_bind,
    CostM.run_pure, CostM.qmuladd, CostM.qmin, CostM.qmax, CostM.qadd, rangeLoQ, rangeHiQ, vals, bvals]
  exact ⟨_, rfl⟩

theorem rangeLo_run (bb : BB Q) (F : AF Q) (env : Env) (c : Cost) :
    ∃ c', (rangeLo Interp.counting bb F).run env c = some (⟨rangeLoQ (bvals bb) (vals F)⟩, c') := by
  simp only [rangeLo, Interp.counting_bind, Interp.counting_pure, Interp.counting_muladd,
    Interp.counting_min, Interp.counting_max, Interp.counting_add, Interp.counting_zero, CostM.run_bind,
    CostM.run_pure, CostM.qmuladd, CostM.qmin, CostM.qmax, CostM.qadd, rangeLoQ, vals, bvals]
  exact ⟨_, rfl⟩

theorem reluAF_run (F : AF Q) (zlo zhi : Q) (env : Env) (c : Cost) :
    ∃ G c', (reluAF Interp.counting F zlo zhi).run env c = some (G, c') ∧
      vals G = reluQ (vals F) zlo.val zhi.val := by
  simp only [reluAF, Interp.counting_bind, Interp.counting_pure, Interp.counting_le, Interp.counting_sub,
    Interp.counting_add, Interp.counting_max, Interp.counting_zero, CostM.run_bind, CostM.run_pure,
    CostM.qle, CostM.qsub, CostM.qadd, CostM.qmax, Interp.counting_selectV_run]
  refine ⟨_, _, rfl, ?_⟩
  by_cases hz : zhi.val + zlo.val ≤ 0
  · simp [vals, reluQ, hz]
  · simp [vals, reluQ, hz]

/-! ## Recursive helpers -/

theorem linComb_run : ∀ (rs : List Q) (Fs : List (AF Q)) (acc : AF Q) (env : Env) (c : Cost),
    ∃ c', (linComb Interp.counting acc rs Fs).run env c =
      some (lift (linCombQ (vals acc) (rs.map Q.val) (Fs.map vals)), c')
  | r :: rs, F :: Fs, acc, env, c => by
    obtain ⟨c1, h1⟩ := addScaled_run acc r F env c
    obtain ⟨c2, h2⟩ := linComb_run rs Fs (lift (addScaledQ (vals acc) r.val (vals F))) env c1
    refine ⟨c2, ?_⟩
    simp only [linComb, Interp.counting_bind, CostM.run_bind, h1, h2, List.map, linCombQ, vals_lift]
  | [], Fs, acc, env, c => ⟨c, rfl⟩
  | _ :: _, [], acc, env, c => ⟨c, rfl⟩

def zQ (p : Nat) (a : Q) (row : List Q) (Fs : List (AF Q)) : AF ℚ :=
  linCombQ (inpAFQ p a.val) (row.map Q.val) (Fs.map vals)

theorem linComb_inp_run (p : Nat) (a : Q) (row : List Q) (Fs : List (AF Q)) (env : Env) (c : Cost) :
    ∃ c', (linComb Interp.counting (inpAF Interp.counting p a) row Fs).run env c =
      some (lift (zQ p a row Fs), c') := by
  obtain ⟨c', h⟩ := linComb_run row Fs (inpAF Interp.counting p a) env c
  exact ⟨c', by rw [h, vals_inpAF]; rfl⟩

theorem unitAF_run (bb : BB Q) (p : Nat) (a : Q) (row : List Q) (Fs : List (AF Q)) (env : Env)
    (c : Cost) :
    ∃ G c', (unitAF Interp.counting bb p a row Fs).run env c = some (G, c') ∧
      vals G = unitQ (bvals bb) p a.val (row.map Q.val) (Fs.map vals) := by
  obtain ⟨c1, h1⟩ := linComb_inp_run p a row Fs env c
  obtain ⟨c2, h2⟩ := rangeAF_run bb (lift (zQ p a row Fs)) env c1
  obtain ⟨G, c3, h3, hG⟩ := reluAF_run (lift (zQ p a row Fs))
    ⟨rangeLoQ (bvals bb) (vals (lift (zQ p a row Fs)))⟩
    ⟨rangeHiQ (bvals bb) (vals (lift (zQ p a row Fs)))⟩ env c2
  refine ⟨G, c3, ?_, ?_⟩
  · simp only [unitAF, Interp.counting_bind, CostM.run_bind, h1, h2, h3]
  · rw [hG, vals_lift]
    rfl

theorem layerAF_run (bb : BB Q) (p : Nat) (Fs : List (AF Q)) :
    ∀ (as : List Q) (rows : List (List Q)) (env : Env) (c : Cost),
    ∃ Gs c', (layerAF Interp.counting bb p Fs as rows).run env c = some (Gs, c') ∧
      Gs.map vals = layerQ (bvals bb) p (Fs.map vals) (as.map Q.val) (rows.map (List.map Q.val))
  | a :: as, row :: rows, env, c => by
    obtain ⟨G, c1, h1, hG⟩ := unitAF_run bb p a row Fs env c
    obtain ⟨Gs, c2, h2, hGs⟩ := layerAF_run bb p Fs as rows env c1
    refine ⟨G :: Gs, c2, ?_, ?_⟩
    · simp only [layerAF, Interp.counting_bind, Interp.counting_pure, CostM.run_bind, CostM.run_pure,
        h1, h2]
    · simp only [List.map, layerQ, hG, hGs]
  | [], rows, env, c => ⟨[], c, rfl, rfl⟩
  | _ :: _, [], env, c => ⟨[], c, rfl, rfl⟩

theorem subList_run : ∀ (xs ys : List Q) (env : Env) (c : Cost),
    ∃ ds c', (subList Interp.counting xs ys).run env c = some (ds, c') ∧
      ds.map Q.val = subListQ (xs.map Q.val) (ys.map Q.val)
  | x :: xs, y :: ys, env, c => by
    obtain ⟨ds, c1, h1, hd⟩ := subList_run xs ys env (c.add "m" 1)
    refine ⟨⟨x.val - y.val⟩ :: ds, c1, ?_, ?_⟩
    · simp only [subList, Interp.counting_bind, Interp.counting_pure, Interp.counting_sub, CostM.run_bind,
        CostM.run_pure, CostM.qsub, h1]
    · simp only [List.map, subListQ, hd]
  | [], ys, env, c => ⟨[], c, rfl, rfl⟩
  | _ :: _, [], env, c => ⟨[], c, rfl, rfl⟩

theorem marginOk_run (bb : BB Q) (Fs : List (AF Q)) (rol roj : List Q) (env : Env) (c : Cost) :
    ∃ c', (marginOk Interp.counting bb Fs rol roj).run env c =
      some (marginQ (bvals bb) (Fs.map vals) (rol.map Q.val) (roj.map Q.val), c') := by
  obtain ⟨ds, c1, h1, hd⟩ := subList_run rol roj env c
  obtain ⟨c2, h2⟩ := linComb_run ds Fs (zeroAF Interp.counting) env c1
  obtain ⟨c3, h3⟩ := rangeLo_run bb
    (lift (linCombQ (vals (zeroAF Interp.counting)) (ds.map Q.val) (Fs.map vals))) env c2
  simp only [marginOk, Interp.counting_bind, Interp.counting_lt, Interp.counting_zero, CostM.run_bind,
    CostM.qlt, h1, h2, h3, marginQ, vals_lift, vals_zeroAF, hd]
  exact ⟨_, rfl⟩

/-! ## Reads of the weights -/

theorem weight_get {name : String} {i : Nat} {env : Env} {c c' : Cost} {v : Q}
    (h : (CostM.weight name i).run env c = some (v, c')) :
    ∃ t : Tensor ℚ, List.lookup name env.weights = some t ∧ v.val = t.get i := by
  obtain ⟨t, ht, -⟩ := CostM.weight_spec h
  exact ⟨t, ht, (CostM.weight_run_get ht h).1⟩

theorem boxBounds_run {b : BoxChk.Box} {env : Env} {c c' : Cost} {bb : BB Q}
    (h : (boxBounds Interp.counting b).run env c = some (bb, c')) :
    ∃ lo hi : Array ℚ, binTables env.weights = some (lo, hi) ∧ bvals bb = bbOf lo hi b := by
  simp only [boxBounds, Interp.counting_bind, Interp.counting_pure, Interp.counting_weight,
    CostM.run_bind, CostM.run_pure] at h
  split at h
  · rename_i L0 c1 e0
    split at h
    · rename_i U0 c2 e1
      split at h
      · rename_i L1 c3 e2
        split at h
        · rename_i U1 c4 e3
          split at h
          · rename_i L2 c5 e4
            split at h
            · rename_i U2 c6 e5
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              obtain ⟨tlo, hlo, v0⟩ := weight_get e0
              obtain ⟨thi, hhi, v1⟩ := weight_get e1
              have v2 := (CostM.weight_run_get hlo e2).1
              have v3 := (CostM.weight_run_get hhi e3).1
              have v4 := (CostM.weight_run_get hlo e4).1
              have v5 := (CostM.weight_run_get hhi e5).1
              refine ⟨tlo.data, thi.data, by simp only [binTables, hlo, hhi], ?_⟩
              simp only [bvals, bbOf, v0, v1, v2, v3, v4, v5, Tensor.get]
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem testBox_run {net : Net Q} {b : BoxChk.Box} {l : Nat} {env : Env} {c c' : Cost} {ok : Bool}
    (h : (testBox Interp.counting net b l).run env c = some (ok, c')) :
    ∃ lo hi : Array ℚ, binTables env.weights = some (lo, hi) ∧
      ok = testBoxQ (netVals net) (bbOf lo hi b) l := by
  simp only [testBox, Interp.counting_bind, CostM.run_bind] at h
  split at h
  · rename_i bb c1 e0
    obtain ⟨lo, hi, ht, hbb⟩ := boxBounds_run e0
    obtain ⟨G1, c2, h1, hG1⟩ := layerAF_run bb 0 [] net.a (net.R.map fun _ => []) env c1
    obtain ⟨G2, c3, h2, hG2⟩ := layerAF_run bb 1 G1 net.a net.R env c2
    obtain ⟨G3, c4, h3, hG3⟩ := layerAF_run bb 2 G2 net.a net.R env c3
    obtain ⟨c5, h4⟩ := marginOk_run bb G3 (net.ro.getD l []) (net.ro.getD (if l = 0 then 1 else 0) []) env c4
    obtain ⟨c6, h5⟩ := marginOk_run bb G3 (net.ro.getD l []) (net.ro.getD (if l = 2 then 1 else 2) []) env c5
    simp only [h1, h2, h3, h4, h5, Interp.counting_band_run, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨lo, hi, ht, ?_⟩
    rw [← h.1, ← hbb]
    simp only [testBoxQ, netVals, hG3, hG2, hG1, List.map_nil, List.map_map, Function.comp_def,
      getD_map_val]
  · cases h

theorem readRow_run (name : String) (t : Tensor ℚ) {env : Env} (ht : List.lookup name env.weights = some t) :
    ∀ (n off : Nat) (c c' : Cost) (xs : List Q),
      (readRow Interp.counting name off n).run env c = some (xs, c') →
      xs.map Q.val = (List.range n).map (fun i => t.get (off + i))
  | 0, off, c, c', xs, h => by
    simp only [readRow, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | n + 1, off, c, c', xs, h => by
    simp only [readRow, Interp.counting_bind, Interp.counting_pure, Interp.counting_weight, CostM.run_bind,
      CostM.run_pure] at h
    split at h
    · rename_i x c1 e1
      split at h
      · rename_i rest c2 e2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have hx := (CostM.weight_run_get ht e1).1
        have ih := readRow_run name t ht n (off + 1) c1 c2 rest e2
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, hx, ih]
        refine List.cons_eq_cons.mpr ⟨rfl, ?_⟩
        apply List.map_congr_left
        intro i _
        simp only [Function.comp]
        congr 1
        omega
      · cases h
    · cases h

theorem readRows_run (name : String) (t : Tensor ℚ) {env : Env} (ht : List.lookup name env.weights = some t)
    (ncols : Nat) :
    ∀ (k off : Nat) (c c' : Cost) (rows : List (List Q)),
      (readRows Interp.counting name ncols off k).run env c = some (rows, c') →
      rows.map (List.map Q.val) =
        (List.range k).map (fun r => (List.range ncols).map (fun i => t.get (off + r * ncols + i)))
  | 0, off, c, c', rows, h => by
    simp only [readRows, Interp.counting_pure, CostM.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | k + 1, off, c, c', rows, h => by
    simp only [readRows, Interp.counting_bind, Interp.counting_pure, CostM.run_bind, CostM.run_pure] at h
    split at h
    · rename_i r c1 e1
      split at h
      · rename_i rest c2 e2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have hr := readRow_run name t ht ncols off c c1 r e1
        have ih := readRows_run name t ht ncols k (off + ncols) c1 c2 rest e2
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, hr, ih]
        refine List.cons_eq_cons.mpr ⟨?_, ?_⟩
        · apply List.map_congr_left
          intro i _
          congr 1
          ring
        · apply List.map_congr_left
          intro r _
          simp only [Function.comp, Nat.succ_eq_add_one]
          apply List.map_congr_left
          intro i _
          congr 1
          ring
      · cases h
    · cases h

end Candidate.Run
