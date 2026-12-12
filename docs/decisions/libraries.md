# Libraries the agent can search and read: Mathlib (4 December 2026)

## What was decided

The agent gets a way to look into Mathlib. A run names the libraries of general mathematics it offers
(`open_lane.libraries: [mathlib]`), and the agent's two reading tools then reach them: `search_library` with
`library`, and `read_file` with the path a search shows. Theorems are not pasted into a prompt for this.

## Why

What the agent had of Mathlib before:

| | |
| --- | --- |
| Use it in a proof | yes: a module may import `Mathlib.<anything>` |
| Read its source | no |
| Search it | no |
| Ask Lean (`exact?`, `#check`) | yes, at a compile each (60 a proof round, 3 in discovery) |

What the runs did with that:

- Accepted proofs imported 11 Mathlib modules in attn-max4-ptl-1 (sums, order, `linarith`, `ring`,
  `positivity`), 1 in linear-max4-ptl-1, and none of their own in the two runs on the recurrent network.
- In rnn-2nd-argmax3-real-ptl-1, 28 of 57 compiles failed, and seven of the errors were names that do not exist:
  `le_or_lt` three times (this Mathlib has `le_or_gt`), `Array.size_toArray` three times, `Bool.and_eq_true.mp`
  once. It never used `exact?`, and `#check` once. Its ten searches were of the Lean project's files, the only
  ones a search reached.
- No run used a larger theorem of Mathlib.

So the agent used Mathlib as far as it remembered it, and its memory is of an older Mathlib than the one
installed (the one for Lean 4.35.0-rc4: 8,599 files, about 190,000 theorems and lemmas).

## How it is built

- A library is a description file, `core/open_lane/library/<name>/LIBRARY.yaml`, read by
  `core/open_lane/libraries.py`. The pipeline's code names no library (a test holds it to that), so another
  library, such as one of our own general theorems, is another folder with its file.
- The same two tools, with more reach: the tools' names and number are unchanged, so nothing changes for a run
  that offers no library, and every run made before is such a run.
- A search ranks: declarations first, each with its statement, then other lines. Without that, a search for a
  theorem's name returns the proofs that use it before the theorem.
- The surface is untouched. It decides, file by file, what the agent sees of the Lean project's own library,
  which also holds rules written for these networks. A library here is another package, shown whole, and no path
  through it reaches the Lean project's files.

## The second library: MechLib (4 December 2026, later the same day)

Mathlib has no ReLU by that name, no softmax, no bound on a linear function over a box and none of the
inequalities that proofs about small networks keep using. Those are now a library of the Lean project,
`MechLib` (its `docs/MECHLIB.md`; the Lean service's policy v22 lets a proof import it), and a second
description file here, `core/open_lane/library/mechlib/LIBRARY.yaml`. A run offers both with

    open_lane:
      libraries: [mathlib, mechlib]

What it holds (167 declarations in 16 files on 4 December 2026), every theorem proved on the standard
axioms: weighted averages; softmax (the bound from a gap between scores, bounds without division, log-sum-exp);
bounding a sum of two terms that share a variable with a summary such as the mean; the spread of a row through a
product; which arrangement makes a weighted average largest (swaps, thresholds); ReLU; a linear function over a
box; a quantity kept as a linear form plus an error; margins; sizes of matrix-vector products from sums of
entries (bounds on the largest singular value); convex functions on boxes; symmetry and counting; sigmoid, tanh
and SiLU; cosine waves over a whole period; how well a map of low rank can approximate (the lower half of
Eckart-Young); the tails of the normal distribution and GELU.

What it does not hold yet: the best constant for GELU against ReLU (it proves exp(-1/2), about 0.607; the best
is about 0.17; for SiLU it proves 0.2785, and the best is about 0.27846), Weyl's inequalities beyond the largest
singular value, Eckart-Young stated with singular values (Mathlib has no min-max theorem for eigenvalues to build
these on), and counted operations: it is theorems for proofs, and what a checker computes with is the counted
language as before.

It imports Mathlib alone and names no network, task or checker (a test in the Lean project holds it to that), so
it is the same for every run. `MechLib/INDEX.md` lists every theorem with its statement, and the agent reads it
with `read_file`.

This is a decision about what agents are given, and it changes what a result means. Three of its files state, as
general inequalities, the proof ideas of the paper this work follows for the attention network: the mean as a
summary, the spread of a row through a product, and the swap of two positions. A run that is offered MechLib and
uses them has applied them, not found them. The words the surfaces forbid in what the pipeline itself shows (low
rank, symmetric, permutation and others) do appear in the library, which is shown whole. A run that is to find
its arguments unaided offers `[mathlib]` alone, or no library.

## What it does not do

- It does not tell an agent anything about its network: Mathlib is the same for every run.
- Mathlib itself gains no theorem. ReLU, softmax, margins and ranges of a linear function over a box are not in
  it; they are in MechLib (above), written in Lean and offered the same way.
- It does not change the prompt's structure. One paragraph says what the tools reach; the Lean that prompts
  paste today is as it was.
- It does not check an import for the agent: a file found by a search is imported by its path with dots, and
  compiles where the Lean project has that module compiled. The dry start says how many are not. (Since
  7 December 2026 the session refuses an import of a MechLib file that the run does not offer: below.)

## Where it is

- `core/open_lane/libraries.py`, `core/open_lane/library/mathlib/LIBRARY.yaml`.
- `core/open_lane/session.py` (`search_library`, `read_file`, `Session.tools`), `core/open_lane/prompt.py`
  (`tools_text`), `core/run_config.py` (`libraries_errors`), `core/loop.py` (`check_libraries`),
  `core/open_lane/dry_start.py`.
- `config/pilot/linear-max4-ptl-3.yaml`, `attn-max4-ptl-2.yaml`, `rnn-2nd-argmax3-real-ptl-2.yaml`,
  `rnn-2nd-argmax10-real-ptl-1.yaml` offer Mathlib.
- Tests: `tests/test_libraries.py`.

## What a proof uses of a library is recorded (7 December 2026)

A library gives the agent theorems it need not prove. To tell afterwards whether a proof applied a library
theorem or found its argument itself, every accepted submission gets a record of what it uses.

- A library's description file may name the Lean namespace its declarations are in (`namespace: MechLib`).
  Mathlib names none: it has no one namespace, and a proof draws on hundreds of its lemmas through tactics.
- When a submission's record is made, Lean reads the modules the service compiled for it and lists every
  declaration of that namespace that any constant of the submission mentions, in a statement, a definition
  or a proof (`--mentions` of core/open_lane/inspect_oleans.lean).
- The answer is kept beside the receipt as `library_uses.json`: per library, each declaration with the file
  that declares it and the constants of the submission that mention it. The record carries the names
  (`library_uses`), and the report lists them beside each proof on the frontier.
- It is a record. No score, status or length depends on it, and the agent is not shown it.

What it does not catch: an agent that reads a library theorem and writes the same argument out in its own
module uses nothing by this record. The session's transcript is where that would show.

## Two views of MechLib: mechlib and mechlib-plus (7 December 2026)

Mathematicians' agents are given all of Mathlib, and the default here is the same: everything. To measure what
the three files with the paper's ideas do to a run, MechLib now comes in two views, and a run names one:

| Name | What the agent can search, read and import |
| --- | --- |
| `mechlib-plus` | all of MechLib (18 files on 7 December 2026) |
| `mechlib` | all but `MeanDiff.lean`, `RowSpread.lean` and `Rearrange.lean` (15 files) |

The three files carry the shortcuts of Gross et al. 2024: the mean as a summary (mean+diff), the spread of a row
through a product (max row-diff) and the arrangement that makes a weighted average largest (the sorting
argument). They hold 26 of the 167 entries of the index. Every other file is general mathematics.

The prepared runs (`linear-max4-ptl-3`, `attn-max4-ptl-2`, `rnn-2nd-argmax3-real-ptl-2`,
`rnn-2nd-argmax10-real-ptl-1` and the free runs built on them) name `mechlib-plus`: they get everything, as
before. Until today `mechlib` meant the whole library: a run made with it before today had all of it.

How the view is kept, all in the pipeline (the Lean service is unchanged):

- A description file may name files it leaves out (`exclude`). They are not listed, searched or read; a path
  is served only when it is, letter for letter, one the library lists, so no other spelling reaches them.
- It may name its index (`index: MechLib/INDEX.md`): served without the sections of the left-out files, its
  line "N declarations in M files." counted again (141 in 13 for `mechlib`). The agent sees no trace of them.
- `imports: offered`: a proof may import a MechLib module only in a run that offers a view of MechLib, and only
  a file that view serves. `lean_check` and `submit_candidate` refuse any other import of one before Lean sees
  it, and nothing is compiled or charged; the module is kept. A run on `[mathlib]` alone can import no MechLib
  file, so a comparison with and without MechLib is clean. `import MechLib` (the whole library) is refused in
  both views, as the Lean service refuses it.
- Before the run, the start checks that the left-out files exist (a rename would make the view quietly whole)
  and that no file the view serves imports one of them (its import would bring their theorems along).
- A run that names both views is refused: they are the same files.

To the agent both views read the same (title MechLib, the same note); only the name in `search_library`'s
`library` differs. The record of what a proof uses (above) works for both.

## Probabilities under normal inputs (10 December 2026)

Five files were added to MechLib (66 statements; 233 in 21 files now), all proved on the standard axioms and
built against Mathlib alone. Plain-words list: `docs/MECHLIB_THEOREMS.md`, sections 14 to 16, 24 and 25.

| File | What it holds | View |
| --- | --- | --- |
| `Events.lean` | pieces inside or outside an event, the union bound in the form a correctness proof uses, inclusion and exclusion for three sets, each ordering of exchangeable coordinates without ties has probability `1/n!` | both |
| `GaussianLinear.lean` | a weighted sum of independent normal numbers is normal; half-spaces through `Φ`; hyperplanes have probability 0; `Φ(-x) = 1 - Φ(x)`; ReLU of a unit is 0 with probability `Φ(-b/‖w‖)`; orderings of normal numbers | both |
| `Moments.lean` | Cantelli's one-sided bound and its form for a margin, variance through Lipschitz maps and ReLU, Jensen for ReLU | both |
| `Homogeneous.lean` | positively homogeneous maps (bias-free ReLU networks) and cones; the inputs such a network gets right form a cone | `mechlib-plus` only |
| `GaussianCones.lean` | sign and rotation invariance, the uniform angle in the plane, Sheppard's formula for two half-spaces, the formula for three | `mechlib-plus` only |

The last two are the idea behind the exact accuracy of a bias-free ReLU network on normal inputs (the solid
angles ARC used for the 3-number network), so `mechlib` leaves them out, as it leaves out the three files with
the shortcuts of Gross et al.: a run on `mechlib` measures whether the agent finds that route by itself. The
prepared runs name `mechlib-plus` and get all of it. Nothing else changed in the pipeline: `exclude` gained two
paths, and the note the agent reads says "numbers, finite sums, functions, matrices and probability measures".

Four more files came the same afternoon (33 statements; 266 in 25 files now), proved and built the same way.
Plain words: sections 17 to 19 and 26.

| File | What it holds | View |
| --- | --- | --- |
| `NormalDensity.lean` | the density `φ` and its tail integrals; the mean and second moment of ReLU of a normal number; `Φ(b) - Φ(a) ≤ (b - a)/√(2π)`; rational brackets for `Φ` near 0; the Mills bound on the tail | both |
| `GaussianSlabs.lean` | a slab of half-width `t` around a hyperplane has probability at most `2t/(‖w‖√(2π))`; unions of slabs; near ties of two coordinates | both |
| `TrigBounds.lean` | rational brackets for cos, sin, arcsin and `√(2π)` | both |
| `OrderStatistics.lean` | which two positions hold the largest values; for exchangeable numbers without ties, each ordered pair with probability `1/(n(n-1))` | `mechlib-plus` only |

`OrderStatistics` is close to the networks whose label is a position by size (the second largest of 3 or of 10
numbers), so `mechlib` leaves it out as well: six files now. The other three are tools for any network on
normal inputs. No file `mechlib` serves names a file it leaves out, in its imports or in its text.

A third batch followed in the evening (18 statements; 284 in 27 files now). Plain words: sections 17, 18, 20
and 27.

| File | What it holds | View |
| --- | --- | --- |
| `ChiSquare.lean` (new) | the size of a normal vector: `E[exp(l Z²)] = 1/√(1 - 2l)`, its power for a sum of squares, and Chernoff's two tails `P(‖x‖² ≥ ns)`, `P(‖x‖² ≤ ns) ≤ (√(s e^(1-s)))ⁿ` | both |
| `NormalDensity.lean` | Gordon's lower bound on the tail, `t φ(t)/(1 + t²)`; the density's helpers made public | both |
| `GaussianSlabs.lean` | a slab and near ties relative to the size of the input, through the chi-square tail | both |
| `GaussianCaps.lean` (new) | when a cap of directions around a unit vector lies in a half-space through the origin, and so in a cone cut out by such half-spaces | `mechlib-plus` only |

`GaussianCaps` belongs with the cone files, so `mechlib` leaves it out: seven files now. The exact probability of
a cap is a regularized incomplete beta function of `c²`; it is not in the library yet (in three dimensions it now
is, see below).

A fourth batch followed (15 statements; 299 in 28 files now). Plain words: sections 16, 17, 20, 27 and 28.

| File | What it holds | View |
| --- | --- | --- |
| `NormalDensity.lean` | `Φ(b) - Φ(a)` as the integral of `φ`; `φ` decreasing on `[0, ∞)`; `(b - a) φ(b) ≤ Φ(b) - Φ(a) ≤ (b - a) φ(a)` on `[0, ∞)` and the mirrored forms, so `Φ` can be bracketed anywhere by cutting an interval into pieces | both |
| `ChiSquare.lean` | `P(x₁² + x₂² ≤ s) = 1 - e^(-s/2)`; `E[e^(-kZ²); Z ≥ 0] = 1/(2√(1 + 2k))`; `P(Z ≥ 0) = 1/2` | both |
| `Moments.lean` | Chebyshev's integral inequality for functions ordered alike; a product measure of a set as the mean of its slices | both |
| `GaussianCaps.lean` | the cap in three dimensions: `P(c‖x‖ ≤ u·x) = (1 - c)/2` for every unit vector `u` (Archimedes), through a completed orthonormal basis | `mechlib-plus` only |
| `GaussianOrthants.lean` (new) | Harris along a direction; Slepian's inequality for upper orthants (Pitt): half-spaces with pairwise nonnegative inner products are positively correlated, for any thresholds, so such a cone has probability at least `2^(-k)` | `mechlib-plus` only |

`GaussianOrthants` gives lower bounds for cones, so it goes with the cone files: `mechlib` leaves out eight files
now.

Then Šidák's inequality for two slabs (4 statements; 303 in 28 files now). Plain words: sections 17 and 28.

| File | What it holds | View |
| --- | --- | --- |
| `NormalDensity.lean` | `φ` larger nearer 0; a window `[-c, c]` shifted by `m` catches less of `N(0, v)` as `|m|` grows | both |
| `GaussianOrthants.lean` | Šidák for two slabs: `P(|u·x| ≤ a) P(|v·x| ≤ c) ≤ P(both)`, for any directions and widths; the proof rotates `u` onto a coordinate, slices, and applies Chebyshev's integral inequality | `mechlib-plus` only |

Then caps in every dimension (11 statements; 314 in 28 files now). Plain words: sections 19, 20 and 27.

| File | What it holds | View |
| --- | --- | --- |
| `TrigBounds.lean` | on `(-π, π)`, `c ≤ cos θ` exactly when `-arccos c ≤ θ ≤ arccos c` | both |
| `ChiSquare.lean` | normal coordinates have the product density; the volume of a ball; `Γ(j + 1/2) / Γ(j + 1)` | both |
| `GaussianCaps.lean` | the cap in two dimensions (`arccos c / π`); two dimensions up through one integral over the cap; closed forms in odd and in even dimensions; ten dimensions written out; any unit vector | `mechlib-plus` only |

The recursion adds two independent coordinates whose squares follow the disk law, so the cap in `d + 2`
dimensions is the cap in `d` dimensions minus one integral, which reduces to the volume of a ball and a
Gaussian moment.

Then concentration of Lipschitz functions (20 statements in a new file; 334 in 29 files now). Plain words:
section 29.

| File | What it holds | View |
| --- | --- | --- |
| `Concentration.lean` (new) | for `f` `L`-Lipschitz for the Euclidean distance and normal inputs: `E[exp(λ (f - E f))] ≤ exp(λ² π² L² / 8)` and the tails `P(f - E f ≥ t) ≤ exp(-2t² / (π² L²))`, with no dimension in them (Maurey and Pisier); the steps: rotating a pair of normal vectors, the Gaussian moment generating function of a weighted sum, Rademacher's theorem under normal inputs, the fundamental theorem of calculus along the path `x sin θ + y cos θ`, and Jensen | both |

It is served in both views: it holds for every Lipschitz function and names no cone, cap or ordering. It
imports only served files and Mathlib; for the rotation of a pair it carries a private copy of the
orthonormal-map lemma of `GaussianCones`, which `mechlib` leaves out. Rademacher's theorem brings 66 Mathlib
modules (manifolds among them) that the cloud had not compiled; the Mac has all of Mathlib.

Then dual certificates, counting by symmetry, the arc-cosine kernel and cones as shares of the ball (20
statements in four existing files; 354 in 29 files now). Plain words: sections 6, 12, 14 and 25.

| File | What it holds | View |
| --- | --- | --- |
| `Boxes.lean` | weak duality with a dual vector as certificate, also over a box with no equation to meet; Farkas's certificate of no solution; strict constraints implied by combinations, empty cones, dropping implied constraints | both |
| `Symmetry.lean` | counting over the classes of finitely many maps that keep a property, exactly and as a lower bound; the size of a class without repeats | both |
| `Events.lean` | probability by symmetry through a fundamental domain; `n!` times the part with increasing coordinates | both |
| `GaussianCones.lean` | the arc-cosine kernel `E[ReLU⟨u, x⟩ ReLU⟨v, x⟩]` in any dimension and in the plane; splitting by a hyperplane through the origin; a cone of many half-spaces with the probability of three; a cone's probability as its share of the unit ball | `mechlib-plus` only |

The new statements of `GaussianCones` stay in `mechlib-plus` only: they are the cone route to the accuracy of
a bias-free ReLU network on normal inputs, and the kernel gives the exact covariances of its hidden units. The
others hold for any linear constraints, any maps and any law, and name no cone or cap.

Then bridges from what a checker can test to probabilities and moments (14 statements in three existing
files; 368 in 29 files now). Plain words: sections 16, 19 and 25. A checker computes with rationals, and
these statements have rationals on the side it computes: a test in additions, products and comparisons, with
no square root, arcsine or `π` in it, gives a bound on an exact probability or moment.

| File | What it holds | View |
| --- | --- | --- |
| `TrigBounds.lean` | `ArcsinCert`: a lower bound on the arcsine of a correlation from a test with no square root; `π` out of a quotient | both |
| `Moments.lean` | Cantelli in moments: `P(M > 0) ≥ E[M]² / E[M²]`, and `m² / Q` from bounds on the two moments | both |
| `GaussianCones.lean` | three half-spaces from below by certificates, with a rational in place of `π`, also for a cone of more rows that follow from three; the mean of one ReLU unit and the arc-cosine kernel between rational ends | `mechlib-plus` only |

The statements in `GaussianCones` stay in `mechlib-plus` only, with the cones and the kernel they bound.

Then the first items of the list of 11 December: LayerNorm and RMSNorm, softmax and attention under moved
scores, and `LDLᵀ` certificates (26 statements, a new file and two existing ones; 394 in 30 files now). Plain
words: sections 4, 10 and 30. All in both views: they hold for any vector, any scores and any matrix.

| File | What it holds | View |
| --- | --- | --- |
| `Normalization.lean` (new) | RMSNorm and LayerNorm (no gain or bias): what they keep and forget, sizes of their outputs, Lipschitz bounds in Euclidean distance, the scale between rationals without a square root | both |
| `Softmax.lean` | weights under scores moved by `δ`: a factor between `e^(-2δ)` and `e^(2δ)`, at most `e^(2δ) - 1` in total; attention under moved scores and values | both |
| `Norms.lean` | `LDLᵀ` certificates: the quadratic form as a weighted sum of squares, nonnegative for `D ≥ 0`, and `σ₁(A)² ≤ λ` from `λI - AᵀA = LDLᵀ` | both |

Then rotary position embeddings and convolutions (16 statements in two new files; 410 in 32 files now),
both in both views. Plain words: sections 31 and 32.

| File | What it holds | View |
| --- | --- | --- |
| `Rotary.lean` (new) | RoPE as turns of pairs of coordinates: the score depends on the positions through their difference alone, and sizes are kept | both |
| `Convolution.lean` (new) | a one-dimensional convolution with a finite filter: shifts commute with it, it is linear, outputs are bounded by the filter's absolute sum, and Young's inequality on a window | both |

Then the Gaussian Poincaré inequality with constant `π²/8` and the tails of random projections
(Johnson–Lindenstrauss): 9 statements in two new files, 419 in 34 files now, both in both views. Plain
words: sections 33 and 34.

| File | What it holds | View |
| --- | --- | --- |
| `Poincare.lean` (new) | `Var f ≤ (π²/8) E[Σ (∂ᵢ f)²]` for `f` Lipschitz under normal inputs, and `Var f ≤ π² L²/8`, from the path of Maurey and Pisier with Jensen for the square | both |
| `RandomProjection.lean` (new) | a Gaussian matrix applied to a unit vector gives independent standard normal entries; the two tails of `‖G x‖²` from the chi-square tails | both |

Then Pinsker's inequality for distributions on a finite set: 9 statements in one new file, 428 in 35 files
now, in both views. Plain words: section 35.

| File | What it holds | View |
| --- | --- | --- |
| `Pinsker.lean` (new) | `kl` and `tvDist` on a finite set; `(Σ |p − q|)² ≤ 2 kl`, `2 tv² ≤ kl`, an event's probabilities within `√(kl/2)`, `kl ≥ 0`; from `x log x + 1 − x ≥ 3(x − 1)²/(2(x + 2))` and Cauchy–Schwarz | both |

Then the cone tools (11 December 2026; the owner: "lets unblock"): with them a proof can measure the cones of
directions a bias-free ReLU network gets right on normal inputs in three dimensions, in place of counting cells.
36 statements in two new files, 464 in 37 files now. Plain words: sections 36 and 37.

| File | What it holds | View |
| --- | --- | --- |
| `TrigTaylor.lean` (new) | Taylor brackets for `sin` and `cos` on `[0, 1]` from the alternating series; `ArcsinBound`, a certificate of `m π/2 + r ≤ arcsin ρ` with `m` in `{-1, 0, 1}`, within about `10⁻⁸` on all of `[-1, 1]` | both |
| `SimplicialCones.lean` (new) | cones of `ℝ³` from three rays as three half-spaces with cross-product normals; their probability and certified lower bounds; signs on a cone from its rays; disjoint cones and fans; sums of disjoint cones below a set's probability | `mechlib-plus` only |

`SimplicialCones` imports `GaussianCones` and carries the cone route further, so it goes with the cone files:
`mechlib` leaves out nine files now. `TrigTaylor` is trigonometry and goes to both views.

Then order statistics, quadrature and cross-entropy (11 December 2026; the owner: "add all the lean theorems you
find relevant ... they should be relevant to all algzoo and then scaling to models that use cross entropy and are
llms"). 53 statements in four new files, 517 in 41 files now. Plain words: sections 38 to 41.

| File | What it holds | View |
| --- | --- | --- |
| `IndependentCoordinates.lean` (new) | conditioning a product measure on some coordinates; ties of probability zero; signs binomial; the law of the maximum, `∫ φ Φᵐ = Φ^(m+1)/(m+1)` | both |
| `TopValues.lean` (new) | given positions hold the top `k` in order with probability `1/n.descFactorial k`; the law of the top values with the rest below them; ranks, each with probability `1/n`, and the law of the value at a given rank (the median, the second largest) | `mechlib-plus` only |
| `Quadrature.lean` (new) | integrals of monotone functions bracketed bin by bin | both |
| `CrossEntropy.lean` (new) | the loss from margins, above and below; a wrong answer costs `log 2`; `P(wrong) ≤ E[loss] / log 2`; logits within `δ` move the loss by at most `2δ` and the output distribution by at most `2δ` in KL; sequence losses | both |

`TopValues` carries `OrderStatistics` further, so it goes with it: `mechlib` leaves out ten files now. The other
three are general probability, numerics and the loss, and go to both views.

Then three more on the same request: 18 statements in three new files, 535 in 44 files now. Plain words: sections
42 to 44.

| File | What it holds | View |
| --- | --- | --- |
| `ConeBounds.lean` (new) | bounds linear in a cone's coefficients through affine maps and ReLU, ray by ray; a margin positive at every ray is positive on the cone, also where units switch on and off inside it | `mechlib-plus` only |
| `MarginLoss.lean` (new) | the expected loss over a cover of regions; under normal inputs `E[exp(−w·x); w·x ≥ 0] ≤ 1/(|w| √(2π))`, so a region where every margin is at least a nonnegative linear form costs at most `Σ_j 1/(|w_j| √(2π))` in expected loss | both |
| `Sequential.lean` (new) | step-by-step bounds on independent inputs read one at a time: all steps hold with probability at least the product of each step's | both |

`ConeBounds` carries the cone route further, so it goes with the cone files: `mechlib` leaves out eleven files
now.

Then two more: 16 statements in two new files, 551 in 46 files now. Plain words: sections 45 and 46.

| File | What it holds | View |
| --- | --- | --- |
| `Layers.lean` (new) | errors through a stack of layers: stand-ins within `ε_k` of layers that stretch by at most `L_k` give an output within `Σ_k ε_k Π_{k<j<m} L_j`; residual layers stretch by `1 + L` | both |
| `SortedValues.lean` (new) | sorted values (the median, the largest, any rank): counting bounds, and sorting does not stretch the largest change of a coordinate | `mechlib-plus` only |

`SortedValues` goes with the order statistics: `mechlib` leaves out twelve files now.

Then two more, both views: 21 statements, 572 in 48 files now. Plain words: sections 47 and 48.

| File | What it holds | View |
| --- | --- | --- |
| `CoordinateErrors.lean` (new) | errors through a stack, one per coordinate, passed on through a nonnegative matrix (a ReLU layer: `|W|`); recurrent ReLU networks on two input sequences; read-outs | both |
| `DatasetLoss.lean` (new) | the loss and accuracy on a finite set of examples: at most `(total loss) / log 2` wrong, totals under moved logits and cell by cell, the floor for predictors that see only a feature | both |

Then one more: 14 statements, 586 in 49 files now. Plain words: section 49.

| File | What it holds | View |
| --- | --- | --- |
| `GaussianRadius.lean` (new) | the radius of a normal vector is independent of every cone: `∫_C g(‖x‖²) = P(C) E[g(‖x‖²)]`, `E[‖x‖² ; C] = n P(C)`, for the losses of networks without biases | `mechlib-plus` only |

It says that the regions of a network without biases are cones, the idea the cone files carry, so it goes with them: `mechlib` leaves out thirteen files now.

Then four more, for all of AlgZoo's families: 24 statements, 610 in 53 files now. Plain words: sections 50 to 53.

| File | What it holds | View |
| --- | --- | --- |
| `ThresholdCounts.lean` (new) | the binomial law of how many independent coordinates satisfy a condition; how many lie above a threshold, with `Φ` | both |
| `SortedLaw.lean` (new) | the law of a sorted value (the median's distribution function) as a sum of binomial terms | `mechlib-plus` only |
| `RankIntervals.lean` (new) | ranks and top values with values in given intervals, bracketed by products (rational for bins of equal probability) | `mechlib-plus` only |
| `StateSets.lean` (new) | sets of states through a stack; a ReLU unit on a box; the zonotope step of a ReLU | both |

The two in `mechlib-plus` only go with the order statistics: `mechlib` leaves out fifteen files now.

Then one more: 7 statements, 617 in 54 files now. Plain words: section 54.

| File | What it holds | View |
| --- | --- | --- |
| `WedgeMoments.lean` (new) | second moments of a linear form on sectors and wedges of the plane under two normal coordinates (closed forms): the exact mean squared error of a piecewise linear map of two normal inputs | `mechlib-plus` only |

It works on the sectors of a network without biases and imports the cone files, so it goes with them: `mechlib` leaves out sixteen files now.

Then three more, for language models such as GPT-2, all in both views: 33 statements, 650 in 57 files now. Plain words: sections 55 to 57.

| File | What it holds | View |
| --- | --- | --- |
| `GeluTanh.lean` (new) | GPT-2's GELU (tanh form): within 0.175 of ReLU, interval arithmetic through it, 1.84-Lipschitz | both |
| `Rounding.lean` (new) | the standard floating-point error model; rounding errors of sums and dot products; Higham's `γₙ` | both |
| `BoundedLogits.lean` (new) | read-outs of a LayerNorm bounded by the weights alone; bilinear forms; softmax weights and the loss from bounded scores and logits | both |

Then one more, both views: 4 statements, 654 in 58 files now (section 58).

| File | What it holds | View |
| --- | --- | --- |
| `NormalizationFloor.lean` (new) | LayerNorm and RMSNorm move by at most `2/√(μ + ε)` times the input's move when one input's variance is at least `μ` | both |

Then one more, both views: 12 statements, 666 in 59 files now (section 59).

| File | What it holds | View |
| --- | --- | --- |
| `RoundingOps.lean` (new) | floating-point errors of `exp`, `tanh`, square roots and divisions; softmax and GPT-2's GELU computed in floating point | both |

Still not formalized: Šidák's inequality for more than two slabs (it needs Anderson's theorem), the sharp
constant in Gaussian concentration (`-t² / (2L²)` in place of `-2t² / (π² L²)`, through the log-Sobolev
inequality), and the Gaussian correlation inequality.
