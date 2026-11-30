import Candidate.BoxSpec
import Candidate.BoxLabel

namespace Candidate.Box

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Cell Candidate.BoxMath

theorem bind_some {α β : Type} {x : CostM α} {f : α → CostM β} {env : Env} {c : Cost} {r : β × Cost}
    (h : (x >>= f).run env c = some r) : ∃ a c', x.run env c = some (a, c') ∧ (f a).run env c' = some r := by
  rw [CostM.run_bind] at h
  split at h
  · rename_i a c' hx
    exact ⟨a, c', hx, h⟩
  · cases h

theorem getD_val (p : List Q) (j : Nat) : (p.getD j ⟨0⟩).val = (p.map Q.val).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[j]? <;> rfl

theorem dotq_of_spec {H : Nat → Q} {g : Nat → ℚ} (hH : ∀ j, j < 4 → (H j).val = g j) (t : Tensor ℚ) (j : Nat) :
    dotq (fun i => (H i).val) t j = dotq g t j := by
  simp only [dotq, hH 0 (by omega), hH 1 (by omega), hH 2 (by omega), hH 3 (by omega)]

theorem dsum_of_spec {H : Nat → Q} {g : Nat → ℚ} (hH : ∀ j, j < 4 → (H j).val = g j) (c : Nat → ℚ) :
    BoxMath.dsum c (fun i => (H i).val) = BoxMath.dsum c g := by
  simp only [BoxMath.dsum, hH 0 (by omega), hH 1 (by omega), hH 2 (by omega), hH 3 (by omega)]

theorem signc4 {P Q' : List Q} {a b : Nat → ℚ} (hP : P.map Q.val = [a 0, a 1, a 2, a 3])
    (hQ : Q'.map Q.val = [b 0, b 1, b 2, b 3])
    (S : ∀ j, j < 4 → SignC ([P, Q'].map fun p => (p.getD j ⟨0⟩).val)) :
    ∀ j, j < 4 → SignC [a j, b j] := by
  intro j hj
  have := S j hj
  simp only [List.map_cons, List.map_nil, getD_val, hP, hQ] at this
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simpa using this

theorem boxTest_spec {c1 c2 : Nat → Q} {l0 u0 l1 u1 l2 u2 : Q} {env : Env} {c c' : Cost} {ti tr : Tensor ℚ}
    (hi : List.lookup "input" env.weights = some ti) (hni : ti.data.size = 4)
    (hr : List.lookup "recurrent" env.weights = some tr) (hnr : tr.data.size = 16)
    (h : (boxTest Interp.counting c1 c2 l0 u0 l1 u1 l2 u2).run env c = some (true, c')) :
    (∀ j, j < 4 → SignC [pre1 ti l0.val j, pre1 ti u0.val j]) ∧
    (∀ j, j < 4 → SignC [pre2 ti tr l0.val l1.val j, pre2 ti tr l0.val u1.val j, pre2 ti tr u0.val l1.val j,
      pre2 ti tr u0.val u1.val j]) ∧
    (∀ j, j < 4 → SignC (corners l0.val u0.val l1.val u1.val l2.val u2.val
      (fun v0 v1 v2 => pre3 ti tr v0 v1 v2 j))) ∧
    (∀ x ∈ corners l0.val u0.val l1.val u1.val l2.val u2.val
      (fun v0 v1 v2 => BoxMath.dsum (fun j => (c1 j).val) (h3q ti tr v0 v1 v2)), 0 < x) ∧
    (∀ x ∈ corners l0.val u0.val l1.val u1.val l2.val u2.val
      (fun v0 v1 v2 => BoxMath.dsum (fun j => (c2 j).val) (h3q ti tr v0 v1 v2)), 0 < x) := by
  simp only [boxTest, Interp.counting_bind] at h
  obtain ⟨x, k, hx1, h⟩ := bind_some h; obtain ⟨P1l, H1l⟩ := x; simp only at h
  obtain ⟨x, k, hx2, h⟩ := bind_some h; obtain ⟨P1u, H1u⟩ := x; simp only at h
  obtain ⟨s1, k, hs1, h⟩ := bind_some h
  obtain ⟨x, k, hxa, h⟩ := bind_some h; obtain ⟨P2a, H2a⟩ := x; simp only at h
  obtain ⟨x, k, hxb, h⟩ := bind_some h; obtain ⟨P2b, H2b⟩ := x; simp only at h
  obtain ⟨x, k, hxc, h⟩ := bind_some h; obtain ⟨P2c, H2c⟩ := x; simp only at h
  obtain ⟨x, k, hxd, h⟩ := bind_some h; obtain ⟨P2d, H2d⟩ := x; simp only at h
  obtain ⟨s2, k, hs2, h⟩ := bind_some h
  obtain ⟨x, k, hya, h⟩ := bind_some h; obtain ⟨P3a, H3a⟩ := x; simp only at h
  obtain ⟨x, k, hyb, h⟩ := bind_some h; obtain ⟨P3b, H3b⟩ := x; simp only at h
  obtain ⟨x, k, hyc, h⟩ := bind_some h; obtain ⟨P3c, H3c⟩ := x; simp only at h
  obtain ⟨x, k, hyd, h⟩ := bind_some h; obtain ⟨P3d, H3d⟩ := x; simp only at h
  obtain ⟨x, k, hye, h⟩ := bind_some h; obtain ⟨P3e, H3e⟩ := x; simp only at h
  obtain ⟨x, k, hyf, h⟩ := bind_some h; obtain ⟨P3f, H3f⟩ := x; simp only at h
  obtain ⟨x, k, hyg, h⟩ := bind_some h; obtain ⟨P3g, H3g⟩ := x; simp only at h
  obtain ⟨x, k, hyh, h⟩ := bind_some h; obtain ⟨P3h, H3h⟩ := x; simp only at h
  obtain ⟨s3, k, hs3, h⟩ := bind_some h
  obtain ⟨da, k, hda, h⟩ := bind_some h
  obtain ⟨db, k, hdb, h⟩ := bind_some h
  obtain ⟨dc, k, hdc, h⟩ := bind_some h
  obtain ⟨dd, k, hdd, h⟩ := bind_some h
  obtain ⟨de, k, hde, h⟩ := bind_some h
  obtain ⟨df, k, hdf, h⟩ := bind_some h
  obtain ⟨dg, k, hdg, h⟩ := bind_some h
  obtain ⟨dh, k, hdh, h⟩ := bind_some h
  obtain ⟨d8, k, hd8, h⟩ := bind_some h
  obtain ⟨t1, k, ht1, h⟩ := bind_some h
  obtain ⟨t2, k, ht2, h⟩ := bind_some h
  rw [Interp.counting_band_run] at h ht1 ht2
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at h ht1 ht2
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h
  simp only [Bool.and_eq_true] at ht2
  obtain ⟨⟨rfl, rfl⟩, -⟩ := ht2
  simp only [Bool.and_eq_true] at ht1
  obtain ⟨⟨rfl, rfl⟩, -⟩ := ht1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := band8_spec hd8
  have S1 := signsOK_spec hs1
  have S2 := signsOK_spec hs2
  have S3 := signsOK_spec hs3
  have L1l := layer1_spec hi hni hx1
  have L1u := layer1_spec hi hni hx2
  have L2a := layerN_spec hi hni hr hnr hxa
  have L2b := layerN_spec hi hni hr hnr hxb
  have L2c := layerN_spec hi hni hr hnr hxc
  have L2d := layerN_spec hi hni hr hnr hxd
  have L3a := layerN_spec hi hni hr hnr hya
  have L3b := layerN_spec hi hni hr hnr hyb
  have L3c := layerN_spec hi hni hr hnr hyc
  have L3d := layerN_spec hi hni hr hnr hyd
  have L3e := layerN_spec hi hni hr hnr hye
  have L3f := layerN_spec hi hni hr hnr hyf
  have L3g := layerN_spec hi hni hr hnr hyg
  have L3h := layerN_spec hi hni hr hnr hyh
  simp only at L1l L1u L2a L2b L2c L2d L3a L3b L3c L3d L3e L3f L3g L3h
  -- layer 2 states as h2q
  have M2a : ∀ j, j < 4 → (H2a j).val = h2q ti tr l0.val l1.val j := fun j hj => by
    rw [L2a.2 j hj, h2q, dotq_of_spec L1l.2]
  have M2b : ∀ j, j < 4 → (H2b j).val = h2q ti tr l0.val u1.val j := fun j hj => by
    rw [L2b.2 j hj, h2q, dotq_of_spec L1l.2]
  have M2c : ∀ j, j < 4 → (H2c j).val = h2q ti tr u0.val l1.val j := fun j hj => by
    rw [L2c.2 j hj, h2q, dotq_of_spec L1u.2]
  have M2d : ∀ j, j < 4 → (H2d j).val = h2q ti tr u0.val u1.val j := fun j hj => by
    rw [L2d.2 j hj, h2q, dotq_of_spec L1u.2]
  have M3a : ∀ j, j < 4 → (H3a j).val = h3q ti tr l0.val l1.val l2.val j := fun j hj => by
    rw [L3a.2 j hj, h3q, Bq, dotq_of_spec M2a]
  have M3b : ∀ j, j < 4 → (H3b j).val = h3q ti tr l0.val l1.val u2.val j := fun j hj => by
    rw [L3b.2 j hj, h3q, Bq, dotq_of_spec M2a]
  have M3c : ∀ j, j < 4 → (H3c j).val = h3q ti tr l0.val u1.val l2.val j := fun j hj => by
    rw [L3c.2 j hj, h3q, Bq, dotq_of_spec M2b]
  have M3d : ∀ j, j < 4 → (H3d j).val = h3q ti tr l0.val u1.val u2.val j := fun j hj => by
    rw [L3d.2 j hj, h3q, Bq, dotq_of_spec M2b]
  have M3e : ∀ j, j < 4 → (H3e j).val = h3q ti tr u0.val l1.val l2.val j := fun j hj => by
    rw [L3e.2 j hj, h3q, Bq, dotq_of_spec M2c]
  have M3f : ∀ j, j < 4 → (H3f j).val = h3q ti tr u0.val l1.val u2.val j := fun j hj => by
    rw [L3f.2 j hj, h3q, Bq, dotq_of_spec M2c]
  have M3g : ∀ j, j < 4 → (H3g j).val = h3q ti tr u0.val u1.val l2.val j := fun j hj => by
    rw [L3g.2 j hj, h3q, Bq, dotq_of_spec M2d]
  have M3h : ∀ j, j < 4 → (H3h j).val = h3q ti tr u0.val u1.val u2.val j := fun j hj => by
    rw [L3h.2 j hj, h3q, Bq, dotq_of_spec M2d]
  -- pre-activation lists
  have E2a : P2a.map Q.val = [pre2 ti tr l0.val l1.val 0, pre2 ti tr l0.val l1.val 1, pre2 ti tr l0.val l1.val 2,
      pre2 ti tr l0.val l1.val 3] := by rw [L2a.1]; simp only [pre2, dotq_of_spec L1l.2]
  have E2b : P2b.map Q.val = [pre2 ti tr l0.val u1.val 0, pre2 ti tr l0.val u1.val 1, pre2 ti tr l0.val u1.val 2,
      pre2 ti tr l0.val u1.val 3] := by rw [L2b.1]; simp only [pre2, dotq_of_spec L1l.2]
  have E2c : P2c.map Q.val = [pre2 ti tr u0.val l1.val 0, pre2 ti tr u0.val l1.val 1, pre2 ti tr u0.val l1.val 2,
      pre2 ti tr u0.val l1.val 3] := by rw [L2c.1]; simp only [pre2, dotq_of_spec L1u.2]
  have E2d : P2d.map Q.val = [pre2 ti tr u0.val u1.val 0, pre2 ti tr u0.val u1.val 1, pre2 ti tr u0.val u1.val 2,
      pre2 ti tr u0.val u1.val 3] := by rw [L2d.1]; simp only [pre2, dotq_of_spec L1u.2]
  have E3 : ∀ (P : List Q) (H : Nat → Q) (v0 v1 v2 : Q),
      P.map Q.val = [dotq (fun i => (H i).val) tr 0 + v2.val * ti.get 0, dotq (fun i => (H i).val) tr 1 + v2.val * ti.get 1,
        dotq (fun i => (H i).val) tr 2 + v2.val * ti.get 2, dotq (fun i => (H i).val) tr 3 + v2.val * ti.get 3] →
      (∀ j, j < 4 → (H j).val = h2q ti tr v0.val v1.val j) →
      P.map Q.val = [pre3 ti tr v0.val v1.val v2.val 0, pre3 ti tr v0.val v1.val v2.val 1,
        pre3 ti tr v0.val v1.val v2.val 2, pre3 ti tr v0.val v1.val v2.val 3] := by
    intro P H v0 v1 v2 hP hH
    rw [hP]; simp only [pre3, Bq, dotq_of_spec hH]
  have E3a := E3 _ _ l0 l1 l2 L3a.1 M2a
  have E3b := E3 _ _ l0 l1 u2 L3b.1 M2a
  have E3c := E3 _ _ l0 u1 l2 L3c.1 M2b
  have E3d := E3 _ _ l0 u1 u2 L3d.1 M2b
  have E3e := E3 _ _ u0 l1 l2 L3e.1 M2c
  have E3f := E3 _ _ u0 l1 u2 L3f.1 M2c
  have E3g := E3 _ _ u0 u1 l2 L3g.1 M2d
  have E3h := E3 _ _ u0 u1 u2 L3h.1 M2d
  refine ⟨signc4 L1l.1 L1u.1 S1, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := S2 j hj
    simp only [List.map_cons, List.map_nil, getD_val, E2a, E2b, E2c, E2d] at this
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simpa using this
  · intro j hj
    have := S3 j hj
    simp only [List.map_cons, List.map_nil, getD_val, E3a, E3b, E3c, E3d, E3e, E3f, E3g, E3h] at this
    simp only [corners]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simpa using this
  · simp only [corners, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← dsum_of_spec M3a]; exact (diffOK_spec hda).1
    · rw [← dsum_of_spec M3b]; exact (diffOK_spec hdb).1
    · rw [← dsum_of_spec M3c]; exact (diffOK_spec hdc).1
    · rw [← dsum_of_spec M3d]; exact (diffOK_spec hdd).1
    · rw [← dsum_of_spec M3e]; exact (diffOK_spec hde).1
    · rw [← dsum_of_spec M3f]; exact (diffOK_spec hdf).1
    · rw [← dsum_of_spec M3g]; exact (diffOK_spec hdg).1
    · rw [← dsum_of_spec M3h]; exact (diffOK_spec hdh).1
  · simp only [corners, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← dsum_of_spec M3a]; exact (diffOK_spec hda).2
    · rw [← dsum_of_spec M3b]; exact (diffOK_spec hdb).2
    · rw [← dsum_of_spec M3c]; exact (diffOK_spec hdc).2
    · rw [← dsum_of_spec M3d]; exact (diffOK_spec hdd).2
    · rw [← dsum_of_spec M3e]; exact (diffOK_spec hde).2
    · rw [← dsum_of_spec M3f]; exact (diffOK_spec hdf).2
    · rw [← dsum_of_spec M3g]; exact (diffOK_spec hdg).2
    · rw [← dsum_of_spec M3h]; exact (diffOK_spec hdh).2

end Candidate.Box
