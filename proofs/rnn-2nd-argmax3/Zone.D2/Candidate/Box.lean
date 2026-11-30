import Candidate.Cell

namespace Candidate.Box

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Sem Candidate.Cell

/-! ## The checker: 3D boxes certified at their 8 corners (fixed activation pattern + positive margins) -/

/-- pre-activation `acc + v * w[j]` and its ReLU -/
def unit2 (I : Interp) (acc v : I.V) (name : String) (j : Nat) : I.M (I.V × I.V) := do
  let d ← I.weight name j
  let a ← I.muladd "c" acc v d
  let h ← I.max "c" a I.zero
  pure (a, h)

/-- layer 1 at `v0`: the four pre-activations and the state -/
def layer1 (I : Interp) (v0 : I.V) : I.M (List I.V × (Nat → I.V)) := do
  let (a0, h0) ← unit2 I I.zero v0 "input" 0
  let (a1, h1) ← unit2 I I.zero v0 "input" 1
  let (a2, h2) ← unit2 I I.zero v0 "input" 2
  let (a3, h3) ← unit2 I I.zero v0 "input" 3
  pure ([a0, a1, a2, a3], fun j => [h0, h1, h2, h3].getD j I.zero)

/-- a later layer from the state `h` and the value `v`: pre-activations `Σ_t h_t R[j,t] + v * in[j]` -/
def layerN (I : Interp) (h : Nat → I.V) (v : I.V) : I.M (List I.V × (Nat → I.V)) := do
  let p0 ← dot I h "recurrent" 0
  let p1 ← dot I h "recurrent" 1
  let p2 ← dot I h "recurrent" 2
  let p3 ← dot I h "recurrent" 3
  let (a0, h0) ← unit2 I p0 v "input" 0
  let (a1, h1) ← unit2 I p1 v "input" 1
  let (a2, h2) ← unit2 I p2 v "input" 2
  let (a3, h3) ← unit2 I p3 v "input" 3
  pure ([a0, a1, a2, a3], fun j => [h0, h1, h2, h3].getD j I.zero)

def minL (I : Interp) (x : I.V) : List I.V → I.M I.V
  | [] => pure x
  | y :: ys => do
    let m ← I.min "c" x y
    minL I m ys

def maxL (I : Interp) (x : I.V) : List I.V → I.M I.V
  | [] => pure x
  | y :: ys => do
    let m ← I.max "c" x y
    maxL I m ys

/-- all entries `≥ 0`, or all `≤ 0` (`0 ≤ min * max`) -/
def signConst (I : Interp) : List I.V → I.M I.B
  | [] => pure I.btrue
  | x :: xs => do
    let mn ← minL I x xs
    let mx ← maxL I x xs
    let p ← I.muladd "c" I.zero mn mx
    I.le "c" I.zero p

/-- for each unit `j < 4`, the `j`-th entries of the lists have a constant sign -/
def signsOK (I : Interp) (ps : List (List I.V)) : I.M I.B := do
  let b0 ← signConst I (ps.map (·.getD 0 I.zero))
  let b1 ← signConst I (ps.map (·.getD 1 I.zero))
  let b2 ← signConst I (ps.map (·.getD 2 I.zero))
  let b3 ← signConst I (ps.map (·.getD 3 I.zero))
  let c0 ← I.band "c" b0 b1
  let c1 ← I.band "c" c0 b2
  I.band "c" c1 b3

def dotc (I : Interp) (c h : Nat → I.V) : I.M I.V := do
  let a ← I.muladd "c" I.zero (c 0) (h 0)
  let b ← I.muladd "c" a (c 1) (h 1)
  let d ← I.muladd "c" b (c 2) (h 2)
  I.muladd "c" d (c 3) (h 3)

/-- both logit differences positive at a corner -/
def diffOK (I : Interp) (c1 c2 h : Nat → I.V) : I.M I.B := do
  let d1 ← dotc I c1 h
  let d2 ← dotc I c2 h
  let b1 ← I.lt "c" I.zero d1
  let b2 ← I.lt "c" I.zero d2
  I.band "c" b1 b2

/-- `readout[lab, j] - readout[m, j]` -/
def cvec (I : Interp) (lab m : Nat) : I.M (Nat → I.V) := do
  let a0 ← I.weight "readout" (lab * 4)
  let a1 ← I.weight "readout" (lab * 4 + 1)
  let a2 ← I.weight "readout" (lab * 4 + 2)
  let a3 ← I.weight "readout" (lab * 4 + 3)
  let b0 ← I.weight "readout" (m * 4)
  let b1 ← I.weight "readout" (m * 4 + 1)
  let b2 ← I.weight "readout" (m * 4 + 2)
  let b3 ← I.weight "readout" (m * 4 + 3)
  let c0 ← I.sub "c" a0 b0
  let c1 ← I.sub "c" a1 b1
  let c2 ← I.sub "c" a2 b2
  let c3 ← I.sub "c" a3 b3
  pure fun j => [c0, c1, c2, c3].getD j I.zero

def band8 (I : Interp) (a b c d e f g h : I.B) : I.M I.B := do
  let x1 ← I.band "c" a b
  let x2 ← I.band "c" x1 c
  let x3 ← I.band "c" x2 d
  let x4 ← I.band "c" x3 e
  let x5 ← I.band "c" x4 f
  let x6 ← I.band "c" x5 g
  I.band "c" x6 h

/-- The box `[l0,u0] × [l1,u1] × [l2,u2]`: the activation pattern is constant on it (checked at the
    corners, layer by layer) and both logit differences are positive at its 8 corners. -/
def boxTest (I : Interp) (c1 c2 : Nat → I.V) (l0 u0 l1 u1 l2 u2 : I.V) : I.M I.B := do
  let (P1l, H1l) ← layer1 I l0
  let (P1u, H1u) ← layer1 I u0
  let s1 ← signsOK I [P1l, P1u]
  let (P2a, H2a) ← layerN I H1l l1
  let (P2b, H2b) ← layerN I H1l u1
  let (P2c, H2c) ← layerN I H1u l1
  let (P2d, H2d) ← layerN I H1u u1
  let s2 ← signsOK I [P2a, P2b, P2c, P2d]
  let (P3a, H3a) ← layerN I H2a l2
  let (P3b, H3b) ← layerN I H2a u2
  let (P3c, H3c) ← layerN I H2b l2
  let (P3d, H3d) ← layerN I H2b u2
  let (P3e, H3e) ← layerN I H2c l2
  let (P3f, H3f) ← layerN I H2c u2
  let (P3g, H3g) ← layerN I H2d l2
  let (P3h, H3h) ← layerN I H2d u2
  let s3 ← signsOK I [P3a, P3b, P3c, P3d, P3e, P3f, P3g, P3h]
  let da ← diffOK I c1 c2 H3a
  let db ← diffOK I c1 c2 H3b
  let dc ← diffOK I c1 c2 H3c
  let dd ← diffOK I c1 c2 H3d
  let de ← diffOK I c1 c2 H3e
  let df ← diffOK I c1 c2 H3f
  let dg ← diffOK I c1 c2 H3g
  let dh ← diffOK I c1 c2 H3h
  let d8 ← band8 I da db dc dd de df dg dh
  let t1 ← I.band "c" s1 s2
  let t2 ← I.band "c" t1 s3
  I.band "c" t2 d8

/-- the chamber of the box `[a0,a0+s) × [a1,a1+s) × [a2,a2+s)`: `(label, other, other)` -/
def chamber (a0 a1 a2 s : Nat) : Option (Nat × Nat × Nat) :=
  if a0 + s ≤ a1 ∧ a1 + s ≤ a2 then some (1, 0, 2)
  else if a0 + s ≤ a2 ∧ a2 + s ≤ a1 then some (2, 0, 1)
  else if a1 + s ≤ a0 ∧ a0 + s ≤ a2 then some (0, 1, 2)
  else if a1 + s ≤ a2 ∧ a2 + s ≤ a0 then some (2, 1, 0)
  else if a2 + s ≤ a0 ∧ a0 + s ≤ a1 then some (0, 2, 1)
  else if a2 + s ≤ a1 ∧ a1 + s ≤ a0 then some (1, 2, 0)
  else none

/-- the box's bit: `bfalse` unless it lies in one chamber -/
def boxBit (I : Interp) (a0 a1 a2 s : Nat) : I.M I.B :=
  match chamber a0 a1 a2 s with
  | none => pure I.bfalse
  | some (lab, m1, m2) => do
    let l0 ← I.weight "values" a0
    let u0 ← I.weight "values" (a0 + s - 1)
    let l1 ← I.weight "values" a1
    let u1 ← I.weight "values" (a1 + s - 1)
    let l2 ← I.weight "values" a2
    let u2 ← I.weight "values" (a2 + s - 1)
    let c1 ← cvec I lab m1
    let c2 ← cvec I lab m2
    boxTest I c1 c2 l0 u0 l1 u1 l2 u2

/-- The octree: a box is counted when it passes and no ancestor did (`pf`: every ancestor failed). -/
def octree (I : Interp) : Nat → I.B → Nat → Nat → Nat → Nat → I.M I.N
  | 0, pf, s, a0, a1, a2 => do
    let ok ← boxBit I a0 a1 a2 s
    let b ← I.band "c" ok pf
    pure (I.nscale (s * s * s) b)
  | d + 1, pf, s, a0, a1, a2 => do
    let ok ← boxBit I a0 a1 a2 s
    let b ← I.band "c" ok pf
    let nb ← I.bnot "c" ok
    let pf' ← I.band "c" nb pf
    let h := s / 2
    let n0 ← octree I d pf' h a0 a1 a2
    let n1 ← octree I d pf' h a0 a1 (a2 + h)
    let n2 ← octree I d pf' h a0 (a1 + h) a2
    let n3 ← octree I d pf' h a0 (a1 + h) (a2 + h)
    let n4 ← octree I d pf' h (a0 + h) a1 a2
    let n5 ← octree I d pf' h (a0 + h) a1 (a2 + h)
    let n6 ← octree I d pf' h (a0 + h) (a1 + h) a2
    let n7 ← octree I d pf' h (a0 + h) (a1 + h) (a2 + h)
    pure (I.nadd (I.nscale (s * s * s) b) (I.nadd n0 (I.nadd n1 (I.nadd n2 (I.nadd n3
      (I.nadd n4 (I.nadd n5 (I.nadd n6 n7))))))))

/-- values strictly increasing: `v[k] < v[k+1]` for `k < n` -/
def monoLoop (I : Interp) : Nat → I.M I.B
  | 0 => pure I.btrue
  | n + 1 => do
    let a ← I.weight "values" n
    let b ← I.weight "values" (n + 1)
    let t ← I.lt "c" a b
    let r ← monoLoop I n
    I.band "c" t r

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
    let mono ← monoLoop I 1023
    octree I (min (plan.getD 0 0) 10) mono 1024 0 0 0
  else
    I.fail

end Candidate.Box
