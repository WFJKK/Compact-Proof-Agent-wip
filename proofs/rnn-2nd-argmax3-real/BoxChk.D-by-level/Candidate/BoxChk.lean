import Protected.N_rnn_2nd_argmax3_real_k1024_s0
import CompactCheck.SpecReal
import CompactCheck.CountedOps

namespace Candidate.BoxChk

open CompactCheck Protected.N_rnn_2nd_argmax3_real_k1024_s0

/-- An affine form in the three inputs with an error interval: the value is `c·x + e`, `elo ≤ e ≤ ehi`. -/
structure AF (V : Type) where
  c0 : V
  c1 : V
  c2 : V
  elo : V
  ehi : V

/-- A box of cells: the bins `[a_p, b_p)` at each position. -/
structure Box where
  a0 : Nat
  b0 : Nat
  a1 : Nat
  b1 : Nat
  a2 : Nat
  b2 : Nat

/-- The real bounds of a box. -/
structure BB (V : Type) where
  L0 : V
  U0 : V
  L1 : V
  U1 : V
  L2 : V
  U2 : V

structure Net (V : Type) where
  a : List V
  R : List (List V)
  ro : List (List V)

section
variable (I : Interp)

def zeroAF : AF I.V := ⟨I.zero, I.zero, I.zero, I.zero, I.zero⟩

/-- The range of a form over the box. -/
def rangeAF (bb : BB I.V) (F : AF I.V) : I.M (I.V × I.V) := do
  let p0 ← I.muladd "r" I.zero F.c0 bb.L0
  let q0 ← I.muladd "r" I.zero F.c0 bb.U0
  let p1 ← I.muladd "r" I.zero F.c1 bb.L1
  let q1 ← I.muladd "r" I.zero F.c1 bb.U1
  let p2 ← I.muladd "r" I.zero F.c2 bb.L2
  let q2 ← I.muladd "r" I.zero F.c2 bb.U2
  let m0 ← I.min "r" p0 q0
  let m1 ← I.min "r" p1 q1
  let m2 ← I.min "r" p2 q2
  let n0 ← I.max "r" p0 q0
  let n1 ← I.max "r" p1 q1
  let n2 ← I.max "r" p2 q2
  let lo ← I.add "r" F.elo m0
  let lo ← I.add "r" lo m1
  let lo ← I.add "r" lo m2
  let hi ← I.add "r" F.ehi n0
  let hi ← I.add "r" hi n1
  let hi ← I.add "r" hi n2
  pure (lo, hi)

/-- The lower end of the range of a form over the box. -/
def rangeLo (bb : BB I.V) (F : AF I.V) : I.M I.V := do
  let p0 ← I.muladd "r" I.zero F.c0 bb.L0
  let q0 ← I.muladd "r" I.zero F.c0 bb.U0
  let p1 ← I.muladd "r" I.zero F.c1 bb.L1
  let q1 ← I.muladd "r" I.zero F.c1 bb.U1
  let p2 ← I.muladd "r" I.zero F.c2 bb.L2
  let q2 ← I.muladd "r" I.zero F.c2 bb.U2
  let m0 ← I.min "r" p0 q0
  let m1 ← I.min "r" p1 q1
  let m2 ← I.min "r" p2 q2
  let lo ← I.add "r" F.elo m0
  let lo ← I.add "r" lo m1
  I.add "r" lo m2

/-- ReLU of a form whose range over the box is `[zlo, zhi]`: zero if `zhi ≤ 0`, else the form with the
    upper error raised by `-zlo` when `zlo < 0`. -/
def reluAF (F : AF I.V) (zlo zhi : I.V) : I.M (AF I.V) := do
  let s ← I.add "u" zhi zlo
  let neg ← I.le "u" s I.zero
  let c0 ← I.selectV "u" neg I.zero F.c0
  let c1 ← I.selectV "u" neg I.zero F.c1
  let c2 ← I.selectV "u" neg I.zero F.c2
  let elo ← I.selectV "u" neg I.zero F.elo
  let t ← I.sub "u" F.ehi zlo
  let m ← I.max "u" F.ehi t
  let zp ← I.max "u" zhi I.zero
  let ehi ← I.selectV "u" neg zp m
  pure ⟨c0, c1, c2, elo, ehi⟩

/-- `acc + r * F`. -/
def addScaled (acc : AF I.V) (r : I.V) (F : AF I.V) : I.M (AF I.V) := do
  let c0 ← I.muladd "l" acc.c0 r F.c0
  let c1 ← I.muladd "l" acc.c1 r F.c1
  let c2 ← I.muladd "l" acc.c2 r F.c2
  let p ← I.muladd "l" I.zero r F.elo
  let q ← I.muladd "l" I.zero r F.ehi
  let m ← I.min "l" p q
  let n ← I.max "l" p q
  let elo ← I.add "l" acc.elo m
  let ehi ← I.add "l" acc.ehi n
  pure ⟨c0, c1, c2, elo, ehi⟩

def linComb (acc : AF I.V) : List I.V → List (AF I.V) → I.M (AF I.V)
  | r :: rs, F :: Fs => do
    let acc' ← addScaled I acc r F
    linComb acc' rs Fs
  | _, _ => pure acc

/-- The form of `x_p * a`. -/
def inpAF (p : Nat) (a : I.V) : AF I.V :=
  ⟨if p = 0 then a else I.zero, if p = 1 then a else I.zero, if p = 2 then a else I.zero, I.zero, I.zero⟩

def unitAF (bb : BB I.V) (p : Nat) (a : I.V) (row : List I.V) (Fs : List (AF I.V)) : I.M (AF I.V) := do
  let z ← linComb I (inpAF I p a) row Fs
  let r ← rangeAF I bb z
  reluAF I z r.1 r.2

def layerAF (bb : BB I.V) (p : Nat) (Fs : List (AF I.V)) : List I.V → List (List I.V) → I.M (List (AF I.V))
  | a :: as, row :: rows => do
    let F ← unitAF I bb p a row Fs
    let rest ← layerAF bb p Fs as rows
    pure (F :: rest)
  | _, _ => pure []

def subList : List I.V → List I.V → I.M (List I.V)
  | x :: xs, y :: ys => do
    let d ← I.sub "m" x y
    let rest ← subList xs ys
    pure (d :: rest)
  | _, _ => pure []

/-- Is `rol · h - roj · h > 0` over the box? -/
def marginOk (bb : BB I.V) (Fs : List (AF I.V)) (rol roj : List I.V) : I.M I.B := do
  let dd ← subList I rol roj
  let F ← linComb I (zeroAF I) dd Fs
  let lo ← rangeLo I bb F
  I.lt "m" I.zero lo

def boxBounds (b : Box) : I.M (BB I.V) := do
  let L0 ← I.weight "bin_lo" (b.a0 - 1)
  let U0 ← I.weight "bin_hi" (b.b0 - 1)
  let L1 ← I.weight "bin_lo" (b.a1 - 1)
  let U1 ← I.weight "bin_hi" (b.b1 - 1)
  let L2 ← I.weight "bin_lo" (b.a2 - 1)
  let U2 ← I.weight "bin_hi" (b.b2 - 1)
  pure ⟨L0, U0, L1, U1, L2, U2⟩

def testBox (net : Net I.V) (b : Box) (l : Nat) : I.M I.B := do
  let bb ← boxBounds I b
  let F1 ← layerAF I bb 0 [] net.a (net.R.map fun _ => [])
  let F2 ← layerAF I bb 1 F1 net.a net.R
  let F3 ← layerAF I bb 2 F2 net.a net.R
  let rol := net.ro.getD l []
  let j1 := if l = 0 then 1 else 0
  let j2 := if l = 2 then 1 else 2
  let ok1 ← marginOk I bb F3 rol (net.ro.getD j1 [])
  let ok2 ← marginOk I bb F3 rol (net.ro.getD j2 [])
  I.band "m" ok1 ok2

def readRow (name : String) : Nat → Nat → I.M (List I.V)
  | _, 0 => pure []
  | off, n+1 => do
    let x ← I.weight name off
    let rest ← readRow name (off+1) n
    pure (x :: rest)

def readRows (name : String) (ncols : Nat) : Nat → Nat → I.M (List (List I.V))
  | _, 0 => pure []
  | off, k+1 => do
    let r ← readRow I name off ncols
    let rest ← readRows name ncols (off + ncols) k
    pure (r :: rest)

end

def Box.vol (b : Box) : Nat := (b.b0 - b.a0) * (b.b1 - b.a1) * (b.b2 - b.a2)
def Box.wmax (b : Box) : Nat := max (b.b0 - b.a0) (max (b.b1 - b.a1) (b.b2 - b.a2))
/-- The gap between two ranges: 1 when adjacent, 0 when they overlap. -/
def gapPQ (ap bp aq bq : Nat) : Nat := max (aq + 1 - bp) (ap + 1 - bq)
def Box.gap (b : Box) : Nat :=
  min (gapPQ b.a0 b.b0 b.a1 b.b1) (min (gapPQ b.a0 b.b0 b.a2 b.b2) (gapPQ b.a1 b.b1 b.a2 b.b2))

/-- The label of every cell of a box whose ranges are pairwise separated: the position of the middle range.
    `none` if the box is not inside the interior bins or its ranges are not separated. -/
def boxLabel (K : Nat) (b : Box) : Option Nat :=
  if 0 < b.a0 && b.a0 < b.b0 && b.b0 < K && 0 < b.a1 && b.a1 < b.b1 && b.b1 < K &&
      0 < b.a2 && b.a2 < b.b2 && b.b2 < K then
    if b.b0 ≤ b.a1 && b.b1 ≤ b.a2 then some 1
    else if b.b0 ≤ b.a2 && b.b2 ≤ b.a1 then some 2
    else if b.b1 ≤ b.a0 && b.b0 ≤ b.a2 then some 0
    else if b.b1 ≤ b.a2 && b.b2 ≤ b.a0 then some 2
    else if b.b2 ≤ b.a0 && b.b0 ≤ b.a1 then some 0
    else if b.b2 ≤ b.a1 && b.b1 ≤ b.a0 then some 1
    else none
  else none

/-- The rule's parameters, per level of the recursion (level `L`: the longest side is in `(2^(L-1), 2^L]`),
    and whether an ancestor of the current box was tested with confidence. -/
structure Params where
  gts : List Nat
  gt : List Nat
  gs : List Nat
  ga : List Nat
  gm : List Nat
  anc : Bool

def paramsOf (plan : List Nat) : Params :=
  ⟨plan.take 11, (plan.drop 11).take 11, (plan.drop 22).take 11, (plan.drop 33).take 11,
    (plan.drop 44).take 11, false⟩

/-- The level of a width: the number of halvings (rounded up) down to 1. -/
def levelOf : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, w => if w ≤ 1 then 0 else levelOf fuel ((w + 1) / 2) + 1

/-- Test this box? Without a confident ancestor: when the gap is at least `gts`; with one: when the gap
    is in the band `[ga, gm)` (`gm = 0`: no upper end). -/
def testRule (P : Params) (b : Box) : Bool :=
  let g := b.gap
  let L := levelOf 12 b.wmax
  1 ≤ g && (if P.anc then
      let ga := P.ga.getD L 0
      let gm := P.gm.getD L 0
      1 ≤ ga && ga ≤ g && (gm = 0 || g < gm)
    else
      let gts := P.gts.getD L 0
      1 ≤ gts && gts ≤ g)

/-- A test made with confidence: its descendants are not retested outside the band. -/
def confRule (P : Params) (b : Box) : Bool :=
  let gt := P.gt.getD (levelOf 12 b.wmax) 0
  testRule P b && 1 ≤ gt && gt ≤ b.gap

/-- Split this box? Always when its ranges overlap; else when the gap is below `gs`. -/
def splitRule (P : Params) (b : Box) : Bool :=
  let g := b.gap
  let gs := P.gs.getD (levelOf 12 b.wmax) 0
  1 < b.wmax && (g = 0 || g < gs)

/-- Test this box? Split it? -/
def decideBox (P : Params) (b : Box) : Bool × Bool := (testRule P b, splitRule P b)

/-- The parameters of the children of `b`. -/
def childP (P : Params) (b : Box) : Params := { P with anc := P.anc || confRule P b }

/-- The two halves of a box along its longest axis. -/
def splitBox (b : Box) : Box × Box :=
  let w0 := b.b0 - b.a0
  let w1 := b.b1 - b.a1
  let w2 := b.b2 - b.a2
  if w1 ≤ w0 && w2 ≤ w0 then
    let m := b.a0 + w0 / 2
    (⟨b.a0, m, b.a1, b.b1, b.a2, b.b2⟩, ⟨m, b.b0, b.a1, b.b1, b.a2, b.b2⟩)
  else if w2 ≤ w1 then
    let m := b.a1 + w1 / 2
    (⟨b.a0, b.b0, b.a1, m, b.a2, b.b2⟩, ⟨b.a0, b.b0, m, b.b1, b.a2, b.b2⟩)
  else
    let m := b.a2 + w2 / 2
    (⟨b.a0, b.b0, b.a1, b.b1, b.a2, m⟩, ⟨b.a0, b.b0, b.a1, b.b1, m, b.b2⟩)

section
variable (I : Interp)

/-- The recursion over boxes: `f` says whether an ancestor passed (its cells are counted there). -/
def go (net : Net I.V) (P : Params) (K : Nat) : Nat → Box → I.B → I.M I.N
  | 0, _, _ => pure I.nzero
  | fuel+1, b, f =>
    let d := decideBox P b
    let children : I.B → I.M I.N := fun f' =>
      if d.2 then do
        let bs := splitBox b
        let n1 ← go net (childP P b) K fuel bs.1 f'
        let n2 ← go net (childP P b) K fuel bs.2 f'
        pure (I.nadd n1 n2)
      else pure I.nzero
    if d.1 then
      match boxLabel K b with
      | some l => do
        let ok ← testBox I net b l
        let nf ← I.bnot "c" f
        let cnt ← I.band "c" ok nf
        let f' ← I.bor "c" f ok
        let n ← children f'
        pure (I.nadd (I.nscale b.vol cnt) n)
      | none => children f
    else children f

end

def D (plan : List Nat) : Checker := fun I => do
  let sa ← I.weightShape "input"
  let sR ← I.weightShape "recurrent"
  let sro ← I.weightShape "readout"
  let na ← I.weightSize "input"
  let nR ← I.weightSize "recurrent"
  let nro ← I.weightSize "readout"
  let nlo ← I.weightSize "bin_lo"
  let nhi ← I.weightSize "bin_hi"
  let K := task.bins
  if sa = [4] && sR = [4, 4] && sro = [3, 4] && na = 4 && nR = 16 && nro = 12 && nlo = K - 1 && nhi = K - 1 then
    let a ← readRow I "input" 0 4
    let R ← readRows I "recurrent" 4 0 4
    let ro ← readRows I "readout" 4 0 3
    go I ⟨a, R, ro⟩ (paramsOf plan) K 40 ⟨1, K - 1, 1, K - 1, 1, K - 1⟩ I.bfalse
  else I.fail

end Candidate.BoxChk
