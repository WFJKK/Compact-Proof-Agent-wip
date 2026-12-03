import Candidate.Run
import Candidate.Glue

/-! # A box that passes the test, with one label, has every cell in it right -/

namespace Candidate.Cells

open CompactCheck CompactCheck.Normal Candidate.BoxChk Candidate.Affine Candidate.Run Candidate.Sem
  Protected.N_rnn_2nd_argmax3_real_k1024_s0

def rng (a b t : Nat) : Bool := decide (a ≤ t) && decide (t < b)

/-- The cell `x` lies in the box `b`. -/
def inBox (b : BoxChk.Box) (x : Input) : Bool :=
  rng b.a0 b.b0 (x.getD 0 0) && (rng b.a1 b.b1 (x.tail.getD 0 0) && rng b.a2 b.b2 (x.tail.tail.getD 0 0))

def L (tA tR tC : Tensor ℚ) (x0 x1 x2 : ℝ) (j : Nat) : ℝ :=
  logit (fun i => ((tA.get i : ℚ) : ℝ)) (fun i => ((tR.get i : ℚ) : ℝ)) (fun i => ((tC.get i : ℚ) : ℝ)) x0 x1 x2 j

theorem label_of_order {x : List ℝ} (hx : x.length = 3) {i j k : Nat} (hi : i < 3) (hj : j < 3)
    (hk : k < 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (xij : x.getD i 0 < x.getD j 0)
    (xjk : x.getD j 0 < x.getD k 0) : secondArgmaxRealLabel x = j :=
  secondArgmaxRealLabel_eq (a := k) (b := j) (by omega) (by omega) xjk (fun p hp hpk hpj => by
    have : p = i := by omega
    subst this
    exact xij)

theorem boxLabel_spec {K : Nat} {b : BoxChk.Box} {l : Nat} (h : boxLabel K b = some l) :
    (0 < b.a0 ∧ b.a0 < b.b0 ∧ b.b0 < K ∧ 0 < b.a1 ∧ b.a1 < b.b1 ∧ b.b1 < K ∧
      0 < b.a2 ∧ b.a2 < b.b2 ∧ b.b2 < K) ∧
    ((l = 1 ∧ b.b0 ≤ b.a1 ∧ b.b1 ≤ b.a2) ∨ (l = 2 ∧ b.b0 ≤ b.a2 ∧ b.b2 ≤ b.a1) ∨
      (l = 0 ∧ b.b1 ≤ b.a0 ∧ b.b0 ≤ b.a2) ∨ (l = 2 ∧ b.b1 ≤ b.a2 ∧ b.b2 ≤ b.a0) ∨
      (l = 0 ∧ b.b2 ≤ b.a0 ∧ b.b0 ≤ b.a1) ∨ (l = 1 ∧ b.b2 ≤ b.a1 ∧ b.b1 ≤ b.a0)) := by
  unfold boxLabel at h
  split_ifs at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq,
    reduceCtorEq] at * <;> omega

theorem q_mono {K : Nat} {q : Nat → ℝ} (hinc : Increasing K q) {i j : Nat} (hi : 0 < i) (hij : i ≤ j)
    (hj : j < K) : q i ≤ q j := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (hinc i j hi h hj).le
  · have : i = j := by omega
    subst this
    exact le_refl _

/-- **A passing box has every cell in it right.** -/
theorem box_cellRight {w : Weights ℚ} {tA tR tC : Tensor ℚ}
    (hA : List.lookup "input" w = some tA) (hR : List.lookup "recurrent" w = some tR)
    (hC : List.lookup "readout" w = some tC)
    (sA : tA.shape = [4]) (nA : tA.data.size = 4) (sR : tR.shape = [4, 4]) (nR : tR.data.size = 16)
    (sC : tC.shape = [3, 4]) (nC : tC.data.size = 12)
    {lo hi : Array ℚ} (ht : binTables w = some (lo, hi)) {b : BoxChk.Box} {l : Nat}
    (hl : boxLabel task.bins b = some l)
    (hT : testBoxQ (netOf tA.get tR.get tC.get) (bbOf lo hi b) l = true)
    {c : Input} (hc : c.length = 3) (hin : inBox b c = true) : CellRight graph w task c := by
  intro lo' hi' ht' q hq hinc x hlen hx
  rw [ht] at ht'
  simp only [Option.some.injEq, Prod.mk.injEq] at ht'
  obtain ⟨rfl, rfl⟩ := ht'
  obtain ⟨⟨a0p, a0b, b0K, a1p, a1b, b1K, a2p, a2b, b2K⟩, hcases⟩ := boxLabel_spec hl
  have hl3 : l < 3 := by omega
  match c, hc, x, hlen with
  | [c0, c1, c2], _, [x0, x1, x2], _ =>
  simp only [inBox, rng, Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.tail_cons] at hin
  obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hin
  have m0 : x0 ∈ bin task.bins q c0 := hx 0 (by simp)
  have m1 : x1 ∈ bin task.bins q c1 := hx 1 (by simp)
  have m2 : x2 ∈ bin task.bins q c2 := hx 2 (by simp)
  -- the box's real bounds hold
  have hInBB : InBB (bbOf lo hi b) x0 x1 x2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((hq b.a0 a0p (by omega)).1.trans (q_mono hinc a0p h0a (by omega))).trans
        (lt_of_mem_bin m0 (by omega)).le
    · exact ((le_of_mem_bin m0 (by omega)).trans (q_mono hinc (by omega) h0b (by omega))).trans
        (hq b.b0 (by omega) b0K).2
    · exact ((hq b.a1 a1p (by omega)).1.trans (q_mono hinc a1p h1a (by omega))).trans
        (lt_of_mem_bin m1 (by omega)).le
    · exact ((le_of_mem_bin m1 (by omega)).trans (q_mono hinc (by omega) h1b (by omega))).trans
        (hq b.b1 (by omega) b1K).2
    · exact ((hq b.a2 a2p (by omega)).1.trans (q_mono hinc a2p h2a (by omega))).trans
        (lt_of_mem_bin m2 (by omega)).le
    · exact ((le_of_mem_bin m2 (by omega)).trans (q_mono hinc (by omega) h2b (by omega))).trans
        (hq b.b2 (by omega) b2K).2
  have hlog := testBoxQ_sound tA.get tR.get tC.get (bbOf lo hi b) l hl3 hT x0 x1 x2 hInBB
  -- the label
  have ord : ∀ (cp cq : Nat) (xp xq : ℝ), xp ∈ bin task.bins q cp → xq ∈ bin task.bins q cq →
      cp < cq → cq < task.bins → xp < xq := fun cp cq xp xq hp hq' hlt hK => bin_lt hinc hlt hK hp hq'
  have hlabel : secondArgmaxRealLabel [x0, x1, x2] = l := by
    rcases hcases with ⟨rfl, o1, o2⟩ | ⟨rfl, o1, o2⟩ | ⟨rfl, o1, o2⟩ | ⟨rfl, o1, o2⟩ | ⟨rfl, o1, o2⟩ |
      ⟨rfl, o1, o2⟩
    · exact label_of_order rfl (i := 0) (j := 1) (k := 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ord c0 c1 x0 x1 m0 m1 (by omega) (by omega))
        (ord c1 c2 x1 x2 m1 m2 (by omega) (by omega))
    · exact label_of_order rfl (i := 0) (j := 2) (k := 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ord c0 c2 x0 x2 m0 m2 (by omega) (by omega))
        (ord c2 c1 x2 x1 m2 m1 (by omega) (by omega))
    · exact label_of_order rfl (i := 1) (j := 0) (k := 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ord c1 c0 x1 x0 m1 m0 (by omega) (by omega))
        (ord c0 c2 x0 x2 m0 m2 (by omega) (by omega))
    · exact label_of_order rfl (i := 1) (j := 2) (k := 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ord c1 c2 x1 x2 m1 m2 (by omega) (by omega))
        (ord c2 c0 x2 x0 m2 m0 (by omega) (by omega))
    · exact label_of_order rfl (i := 2) (j := 0) (k := 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ord c2 c0 x2 x0 m2 m0 (by omega) (by omega))
        (ord c0 c1 x0 x1 m0 m1 (by omega) (by omega))
    · exact label_of_order rfl (i := 2) (j := 1) (k := 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (ord c2 c1 x2 x1 m2 m1 (by omega) (by omega))
        (ord c1 c0 x1 x0 m1 m0 (by omega) (by omega))
  have hlab : task.label [x0, x1, x2] = l := hlabel
  refine ⟨rfl, ⟨[1, 3], #[L tA tR tC x0 x1 x2 0, L tA tR tC x0 x1 x2 1, L tA tR tC x0 x1 x2 2]⟩,
    Glue.semGraphIn_real w tA tR tC hA hR hC sA nA sR nR sC nC x0 x1 x2, rfl, ?_, ?_⟩
  · rw [hlab]
    exact hl3
  · intro j hj hne
    rw [hlab] at hne ⊢
    have hj3 : j < 3 := hj
    have := hlog j hj3 hne
    interval_cases l <;> interval_cases j <;> first | exact this | exact absurd rfl hne

end Candidate.Cells
