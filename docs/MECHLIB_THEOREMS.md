# MechLib in plain words

All 666 statements of MechLib, the project's library of general theorems, each said simply. The exact Lean statements are in [`MechLib/INDEX.md`](https://github.com/WFJKK/Compact-Proof-Checker/blob/425fe362ad1fbb6f23dedefe5eaa1841625f50ec/MechLib/INDEX.md) of the Lean project.

A run offers the agent all of it (`open_lane.libraries: [mathlib, mechlib-plus]`) or all but sections 21 to 28, 37, 39, 42, 46, 49, 51, 52 and 54 (`[mathlib, mechlib]`), the sixteen files close to a problem the runs pose, which it then cannot search, read or import.

How to read this:

- Every statement is about numbers, sums, functions, matrices or probabilities. None is about a particular network.
- Every statement is proved in Lean. The agent may use it without proving it again.
- A line that starts with "Definition" introduces a function. Every other line is a fact.
- The first 20 sections are building blocks: facts about one component (section 6 also with dual certificates for linear constraints, section 12 with counting by symmetry), and (sections 14 to 20) about probabilities of events (with probability by symmetry), normal inputs through a linear layer, means and variances, the normal density, thin slabs, rational brackets for arcsines, and the size of a normal vector. Sections 21 to 23 are the shortcuts of Gross et al. (2024): statements that checking fewer cases is enough. Sections 24 and 25 carry the idea behind the exact accuracy of a bias-free ReLU network on normal inputs: the inputs it gets right form a cone, and cones cut out by up to three half-spaces have exact probabilities; section 25 also splits cones by planes through the origin, gives a cone's probability as its share of the ball, and the exact second moments of two ReLU units (the arc-cosine kernel). Section 26 is about which two positions hold the largest of exchangeable numbers, close to the networks whose label is a position by size; section 27 about caps of directions (when one lies inside a cone, and its exact probability in every dimension); section 28 about half-spaces and slabs that are positively correlated (Harris, Slepian, Šidák). Sections 29 to 35 are building blocks again: concentration of Lipschitz functions of normal inputs, LayerNorm and RMSNorm, rotary position embeddings, convolutions, the Poincaré inequality, random projections, and Pinsker's inequality. Section 36 brackets sine and cosine and bounds arcsines on all of [-1, 1]; section 37 goes with sections 24 and 25: cones of three dimensions given by their rays, their probabilities from certificates, and sums of disjoint cones below a set's probability. Sections 38 to 41: independent coordinates (conditioning on some, signs, the law of the maximum), the top values and the ranks of exchangeable numbers (close to the networks whose label is a position by size), integrals bracketed bin by bin, and the cross-entropy loss bounded from the logits, which carries over to every model trained with cross-entropy, language models included. Sections 42 to 44: bounds on a cone from its rays that pass through ReLU where units switch on and off (close to the real-input networks), the expected loss over regions and from linear margins under normal inputs, and step-by-step bounds for networks that read independent inputs one at a time. Section 45 carries errors through a stack of layers (a model and its simplified stand-in, layer by layer); section 46 is about sorted values (close to the real-input networks); section 47 carries the errors coordinate by coordinate (recurrent networks included); section 48 is about the loss and accuracy on a finite set of examples, as a language model is judged; section 49 shows that the radius of a normal vector is independent of every cone, for the losses of networks without biases (close to the real-input networks); section 50 is the binomial law of how many coordinates satisfy a condition; sections 51 and 52 give the law of sorted values and brackets by products for ranks and top values in given intervals (close to the real-input networks); section 53 follows sets of states (boxes, zonotopes) through a stack; section 54 gives second moments on sectors of the plane, the exact mean squared error of a piecewise linear map of two normal inputs (close to the real-input networks). Sections 55 to 59 are for language models such as GPT-2: its GELU, floating-point rounding errors of sums and dot products, the logits and attention scores that a LayerNorm bounds by the weights alone, how far a LayerNorm moves when the variance has a floor, and the floating-point errors of exp, tanh, square roots, divisions, softmax and GELU.
- Ten of the building blocks are standard facts that the paper also states: four in section 5 (an average lies between its smallest and largest value) and six in section 10 (the √2 bound, the product bound, the two sums of squared entries).

| Section | File | Statements |
| --- | --- | ---: |
| 1. ReLU | `MechLib/ReLU.lean` | 21 |
| 2. Sigmoid, tanh and SiLU | `MechLib/Activations.lean` | 16 |
| 3. The normal distribution and GELU | `MechLib/Gaussian.lean` | 12 |
| 4. Softmax | `MechLib/Softmax.lean` | 28 |
| 5. Weighted sums and averages | `MechLib/WeightedAverage.lean` | 9 |
| 6. A linear function over a box | `MechLib/Boxes.lean` | 18 |
| 7. A quantity known as a formula plus an error | `MechLib/Affine.lean` | 7 |
| 8. Convex functions on ranges and boxes | `MechLib/Convexity.lean` | 6 |
| 9. Margins: when the winning output stays the winner | `MechLib/Margins.lean` | 6 |
| 10. Sizes of matrix-vector products | `MechLib/Norms.lean` | 22 |
| 11. How well a low-rank map can approximate | `MechLib/LowRank.lean` | 2 |
| 12. Symmetry and counting | `MechLib/Symmetry.lean` | 8 |
| 13. Waves over a whole period | `MechLib/Fourier.lean` | 5 |
| 14. Probabilities of events, through pieces | `MechLib/Events.lean` | 9 |
| 15. Normal inputs through a linear layer | `MechLib/GaussianLinear.lean` | 15 |
| 16. Means, variances and one-sided tails | `MechLib/Moments.lean` | 11 |
| 17. The normal density, moments through ReLU and brackets for Φ | `MechLib/NormalDensity.lean` | 34 |
| 18. Thin slabs and near ties under normal inputs | `MechLib/GaussianSlabs.lean` | 5 |
| 19. Rational brackets for arcsin, sine, cosine and √(2π) | `MechLib/TrigBounds.lean` | 10 |
| 20. The size of a normal vector | `MechLib/ChiSquare.lean` | 12 |
| 21. Mean plus difference (a shortcut of Gross et al.) | `MechLib/MeanDiff.lean` | 12 |
| 22. Row spread through a product (a shortcut of Gross et al.) | `MechLib/RowSpread.lean` | 7 |
| 23. Which arrangement is the worst case (a shortcut of Gross et al.) | `MechLib/Rearrange.lean` | 7 |
| 24. Positively homogeneous maps and cones (close to the real-input networks) | `MechLib/Homogeneous.lean` | 30 |
| 25. Normal inputs: symmetries, wedges and cones (close to the real-input networks) | `MechLib/GaussianCones.lean` | 21 |
| 26. The top two of exchangeable numbers (close to the real-input networks) | `MechLib/OrderStatistics.lean` | 7 |
| 27. Caps of directions inside cones (close to the real-input networks) | `MechLib/GaussianCaps.lean` | 12 |
| 28. Half-spaces and slabs positively correlated: Harris, Slepian and Šidák (close to the real-input networks) | `MechLib/GaussianOrthants.lean` | 3 |
| 29. Concentration of Lipschitz functions under normal inputs | `MechLib/Concentration.lean` | 20 |
| 30. LayerNorm and RMSNorm | `MechLib/Normalization.lean` | 19 |
| 31. Rotary position embeddings (RoPE) | `MechLib/Rotary.lean` | 10 |
| 32. Convolutions | `MechLib/Convolution.lean` | 6 |
| 33. The variance of a Lipschitz function of normal inputs (Poincaré) | `MechLib/Poincare.lean` | 6 |
| 34. Random projections (Johnson–Lindenstrauss) | `MechLib/RandomProjection.lean` | 3 |
| 35. Kullback–Leibler divergence and Pinsker's inequality | `MechLib/Pinsker.lean` | 9 |
| 36. Taylor brackets for sine and cosine, and arcsine bounds on all of [-1, 1] | `MechLib/TrigTaylor.lean` | 13 |
| 37. Cones of three dimensions from their rays (close to the real-input networks) | `MechLib/SimplicialCones.lean` | 23 |
| 38. Independent coordinates: conditioning on some, signs, the maximum | `MechLib/IndependentCoordinates.lean` | 12 |
| 39. The top values and the ranks of exchangeable numbers (close to the real-input networks) | `MechLib/TopValues.lean` | 17 |
| 40. Integrals bracketed bin by bin | `MechLib/Quadrature.lean` | 7 |
| 41. Cross-entropy: bounds from the logits | `MechLib/CrossEntropy.lean` | 17 |
| 42. Bounds on a cone from its rays (close to the real-input networks) | `MechLib/ConeBounds.lean` | 8 |
| 43. The expected loss over regions, and from linear margins under normal inputs | `MechLib/MarginLoss.lean` | 6 |
| 44. Steps with a chance each, on independent inputs | `MechLib/Sequential.lean` | 4 |
| 45. Errors through a stack of layers | `MechLib/Layers.lean` | 9 |
| 46. Sorted values move no more than the values (close to the real-input networks) | `MechLib/SortedValues.lean` | 7 |
| 47. Errors through a stack of layers, coordinate by coordinate | `MechLib/CoordinateErrors.lean` | 15 |
| 48. Loss and accuracy on a finite set of examples | `MechLib/DatasetLoss.lean` | 6 |
| 49. The radius of a normal vector is independent of every cone (close to the real-input networks) | `MechLib/GaussianRadius.lean` | 14 |
| 50. How many coordinates satisfy a condition: the binomial law | `MechLib/ThresholdCounts.lean` | 10 |
| 51. The law of the sorted values (close to the real-input networks) | `MechLib/SortedLaw.lean` | 3 |
| 52. Ranks and top values in given intervals, bracketed by products (close to the real-input networks) | `MechLib/RankIntervals.lean` | 7 |
| 53. Sets of states through a stack of layers | `MechLib/StateSets.lean` | 4 |
| 54. Second moments on sectors of the plane (close to the real-input networks) | `MechLib/WedgeMoments.lean` | 7 |
| 55. GPT-2's GELU | `MechLib/GeluTanh.lean` | 19 |
| 56. Floating-point arithmetic: the standard error model | `MechLib/Rounding.lean` | 9 |
| 57. Bounded logits, bounded attention scores | `MechLib/BoundedLogits.lean` | 5 |
| 58. LayerNorm and RMSNorm with a floor on the variance | `MechLib/NormalizationFloor.lean` | 4 |
| 59. Floating-point errors of exp, tanh, square root and division | `MechLib/RoundingOps.lean` | 12 |
| Total | 59 files | 666 |

## 1. ReLU

`MechLib/ReLU.lean`, 21 statements. `ReLU(x) = max(x, 0)`. Basic facts, and straight lines that lie above or below it.

- `relu`: Definition: `ReLU(x) = max(x, 0)`.
- `relu_def`: The same as a formula to rewrite with: `ReLU(x) = max(x, 0)`.
- `relu_eq_posPart`: ReLU is what Mathlib calls the positive part, `x⁺`. This connects it to Mathlib's lemmas.
- `relu_nonneg`: `ReLU(x) ≥ 0`.
- `le_relu`: `x ≤ ReLU(x)`.
- `relu_of_nonneg`: If `x ≥ 0` then `ReLU(x) = x`.
- `relu_of_nonpos`: If `x ≤ 0` then `ReLU(x) = 0`.
- `relu_zero`: `ReLU(0) = 0`.
- `relu_mono`: ReLU is increasing (as a property of the function).
- `relu_le_relu`: If `x ≤ y` then `ReLU(x) ≤ ReLU(y)`.
- `relu_le_of_le`: If `x ≤ u` and `u ≥ 0` then `ReLU(x) ≤ u`.
- `relu_mem_Icc`: If `l ≤ x ≤ u` then `ReLU(l) ≤ ReLU(x) ≤ ReLU(u)`: a range goes to a range.
- `relu_eq_half`: `ReLU(x) = (x + |x|) / 2`.
- `abs_relu_sub_relu_le`: ReLU never stretches a difference: `|ReLU(x) − ReLU(y)| ≤ |x − y|`.
- `relu_add_le`: `ReLU(x + y) ≤ ReLU(x) + ReLU(y)`.
- `relu_mul_of_nonneg`: For `c ≥ 0`: `ReLU(c·x) = c·ReLU(x)`.
- `relu_sub_relu_neg`: `ReLU(x) − ReLU(−x) = x`.
- `relu_add_relu_neg`: `ReLU(x) + ReLU(−x) = |x|`.
- `mul_le_relu`: Any line through 0 with slope `t` between 0 and 1 lies below ReLU: `t·x ≤ ReLU(x)`.
- `relu_le_chord_of_nonpos_of_nonneg`: For `x` in `[l, u]` with `l ≤ 0 ≤ u`: ReLU lies below the straight line from `(l, 0)` to `(u, u)`: `ReLU(x) ≤ u·(x − l)/(u − l)`.
- `relu_le_chord`: For `x` in any range `[l, u]`: ReLU lies below the straight line joining its two end points.

## 2. Sigmoid, tanh and SiLU

`MechLib/Activations.lean`, 16 statements. `σ(x) = 1/(1 + e^(−x))` is the sigmoid. `SiLU(x) = x·σ(x)`.

- `sigmoid`: Definition: `σ(x) = 1/(1 + e^(−x))`.
- `sigmoid_def`: The same as a formula to rewrite with.
- `sigmoid_pos`: `σ(x) > 0`.
- `sigmoid_lt_one`: `σ(x) < 1`.
- `sigmoid_zero`: `σ(0) = 1/2`.
- `sigmoid_neg`: `σ(−x) = 1 − σ(x)`.
- `sigmoid_le_sigmoid`: σ is increasing: `x ≤ y` gives `σ(x) ≤ σ(y)`.
- `one_sub_sigmoid_le`: σ is close to 1 for large x: `1 − σ(x) ≤ e^(−x)`.
- `sigmoid_le_exp`: σ is close to 0 for very negative x: `σ(x) ≤ e^x`.
- `tanh_eq_sigmoid`: `tanh(x) = 2·σ(2x) − 1`.
- `abs_tanh_lt_one`: `|tanh(x)| < 1`.
- `div_one_add_exp_le`: For `t ≥ 0`: `t/(1 + e^t) ≤ 1/3`. A helper for the next bound.
- `div_one_add_exp_le_sharp`: For every `t`: `t/(1 + e^t) ≤ 0.2785`. The true maximum is about 0.27846.
- `silu`: Definition: `SiLU(x) = x·σ(x)`.
- `silu_def`: The same as a formula to rewrite with.
- `abs_silu_sub_relu_le`: SiLU is never far from ReLU: `|SiLU(x) − ReLU(x)| ≤ 0.2785`.

## 3. The normal distribution and GELU

`MechLib/Gaussian.lean`, 12 statements. `Φ(x)` is the chance that a standard normal number is at most `x`. `GELU(x) = x·Φ(x)`.

- `normalCdf`: Definition of `Φ`.
- `normalCdf_def`: The same as a formula to rewrite with.
- `normalCdf_nonneg`: `Φ(x) ≥ 0`.
- `normalCdf_le_one`: `Φ(x) ≤ 1`.
- `stdNormal_real_Ici_le`: Upper tail: for `a ≥ 0`, the chance of a value of at least `a` is at most `e^(−a²/2)`.
- `stdNormal_real_Iic_neg_le`: Lower tail: for `a ≥ 0`, the chance of a value of at most `−a` is at most `e^(−a²/2)`.
- `normalCdf_neg_le`: The lower tail written with Φ: `Φ(−a) ≤ e^(−a²/2)` for `a ≥ 0`.
- `one_sub_normalCdf_le`: The upper tail written with Φ: `1 − Φ(x) ≤ e^(−x²/2)` for `x ≥ 0`.
- `mul_exp_neg_sq_le`: `t·e^(−t²/2) ≤ e^(−1/2)` for every `t`. A helper for the last bound.
- `gelu`: Definition: `GELU(x) = x·Φ(x)`.
- `gelu_def`: The same as a formula to rewrite with.
- `abs_gelu_sub_relu_le`: GELU is never far from ReLU: `|GELU(x) − ReLU(x)| ≤ e^(−1/2) ≈ 0.607`. The true maximum is about 0.17; that sharper bound is not proved.

## 4. Softmax

`MechLib/Softmax.lean`, 28 statements. Scores `z_1 … z_n` become weights `softmax_i = e^(z_i) / Σ_j e^(z_j)`. `LSE(z) = log Σ_j e^(z_j)` is log-sum-exp.

- `softmax`: Definition of the softmax weight of index `i`.
- `softmax_def`: The same as a formula to rewrite with.
- `sum_exp_pos`: The denominator `Σ_j e^(z_j)` is positive.
- `sum_exp_nonneg`: The denominator is not negative (also for an empty set).
- `exp_le_sum_exp`: One term is at most the whole sum: `e^(z_i) ≤ Σ_j e^(z_j)`.
- `softmax_nonneg`: `softmax_i ≥ 0`.
- `softmax_pos`: `softmax_i > 0`.
- `softmax_le_one`: `softmax_i ≤ 1`.
- `sum_softmax`: The weights sum to 1.
- `softmax_add_const`: Adding the same constant to every score changes no weight.
- `softmax_div_softmax`: The ratio of two weights depends only on the score difference: `softmax_i / softmax_j = e^(z_i − z_j)`.
- `softmax_le_softmax`: A larger score gets a larger weight.
- `softmax_ge_of_mul_le`: A lower bound without division: if `p·Σ_j e^(z_j) ≤ e^(z_i)` then `p ≤ softmax_i`.
- `softmax_le_of_le_mul`: An upper bound without division: if `e^(z_i) ≤ p·Σ_j e^(z_j)` then `softmax_i ≤ p`.
- `sum_exp_le_of_gap`: If score `i` leads every other score by at least `g`: `Σ_j e^(z_j) ≤ e^(z_i)·(1 + (n − 1)·e^(−g))`.
- `softmax_ge_of_gap`: So the leader's weight is at least `1/(1 + (n − 1)·e^(−g))`.
- `softmax_le_exp_neg_gap`: A score that trails another by `g` has weight at most `e^(−g)`.
- `softmaxAverage_le`: A softmax-weighted average of values is at most the largest value.
- `le_softmaxAverage`: And at least the smallest value.
- `softmaxAverage_ge_of_gap`: If the leader (gap `g`) has value at least `a` and every value is at least `b ≤ a`, the weighted average is at least `p·a + (1 − p)·b` with `p = 1/(1 + (n − 1)·e^(−g))`.
- `logSumExp`: Definition of `LSE`.
- `le_logSumExp`: `z_i ≤ LSE(z)`: log-sum-exp is at least every score.
- `logSumExp_le`: If every score is at most `M` then `LSE(z) ≤ M + log n`.
- `softmax_eq_exp_sub_logSumExp`: `softmax_i = e^(z_i − LSE(z))`.
- `softmax_le_exp_mul_softmax`: Scores moved by at most `δ` each move a weight by a factor of at most `e^(2δ)`: `softmax_i(z') ≤ e^(2δ)·softmax_i(z)`.
- `exp_neg_mul_softmax_le`: And from below: `e^(−2δ)·softmax_i(z) ≤ softmax_i(z')`.
- `sum_abs_softmax_sub_le`: All the weights together move by at most `e^(2δ) − 1`: `Σ |softmax_i(z') − softmax_i(z)| ≤ e^(2δ) − 1`.
- `abs_softmaxAverage_sub_le`: Attention under moved scores and values: with scores within `δ`, values within `η`, and every old value at most `V` in size, the output moves by at most `(e^(2δ) − 1)·V + η`.

## 5. Weighted sums and averages

`MechLib/WeightedAverage.lean`, 9 statements. Weights `w_i ≥ 0` on values `v_i`. An average means the weights sum to 1. Attention outputs are such averages.

- `weightedSum_le_mul`: If every value is at most `M`: `Σ w_i·v_i ≤ (Σ w_i)·M`.
- `mul_le_weightedSum`: If every value is at least `m`: `(Σ w_i)·m ≤ Σ w_i·v_i`.
- `weightedAverage_le`: An average is at most the largest value.
- `le_weightedAverage`: An average is at least the smallest value.
- `weightedAverage_sub_le`: Two different weightings of the same values differ by at most `M − m`, the range of the values.
- `weightedAverage_eq_add`: For any constant `c`: `Σ w_i·v_i = c + Σ w_i·(v_i − c)`.
- `weightedAverage_ge_of_weight`: If one index has weight at least `p` and value at least `a`, and every value is at least `b ≤ a`: the average is at least `p·a + (1 − p)·b`.
- `weightedAverage_le_of_weight`: The mirror image: if that index has value at most `a` and every value is at most `b ≥ a`: the average is at most `p·a + (1 − p)·b`.
- `weightedSum_le_of_transfer`: Moving some weight from an index with a smaller value to one with a larger value does not lower the sum.

## 6. A linear function over a box

`MechLib/Boxes.lean`, 18 statements. Each `x_i` is only known to lie in a range `[l_i, u_i]` (a box). These give the exact range of `Σ a_i·x_i`.

- `mul_le_max_mul_add_min_mul`: One term, from above: `a·x ≤ max(a,0)·u + min(a,0)·l`. In words: use the upper end if `a` is positive, the lower end if negative.
- `max_mul_add_min_mul_le_mul`: One term, from below: `max(a,0)·l + min(a,0)·u ≤ a·x`.
- `sum_mul_le_of_mem_box`: The whole sum, from above: `Σ a_i·x_i ≤ Σ (max(a_i,0)·u_i + min(a_i,0)·l_i)`.
- `le_sum_mul_of_mem_box`: The whole sum, from below.
- `sum_mul_upperCorner`: That upper bound is reached at a corner of the box (take `u_i` where `a_i ≥ 0`, else `l_i`), so it cannot be improved.
- `sum_mul_lowerCorner`: The lower bound is reached at the opposite corner.
- `abs_sum_mul_sub_le`: The same in centre-and-radius form: if `|x_i − c_i| ≤ r_i` then `|Σ a_i·x_i − Σ a_i·c_i| ≤ Σ |a_i|·r_i`.
- `max_mul_add_min_mul_eq`: The two forms agree: `max(a,0)·u + min(a,0)·l = a·(l+u)/2 + |a|·(u−l)/2`.
- `le_of_monotone_of_mem_box`: For a function that increases in every coordinate: `l ≤ x ≤ u` gives `f(l) ≤ f(x) ≤ f(u)`.

Linear constraints `Σ_i A_ji·x_i ≤ b_j`: a vector `y ≥ 0` is a certificate a checker can supply, and these turn it into a bound.

- `sum_comb_mul_eq`: The two orders of a double sum: `Σ_i (Σ_j y_j·A_ji)·x_i = Σ_j y_j·Σ_i A_ji·x_i`.
- `sum_mul_le_of_dual`: Weak duality: if `x` meets the constraints and `y ≥ 0` has `Σ_j y_j·A_ji = c_i` for every `i`, then `Σ c_i·x_i ≤ Σ y_j·b_j`.
- `sum_mul_le_of_dual_of_nonneg`: The same for `x ≥ 0`, where `c_i ≤ Σ_j y_j·A_ji` is enough.
- `sum_mul_le_of_dual_box`: With a box `l ≤ x ≤ u` as well, every `y ≥ 0` gives a bound, with no equation to meet: `Σ y_j·b_j` plus the largest value over the box of the part of `c` that `y` does not cover.
- `not_forall_sum_mul_le_of_dual`: No solution (Farkas's certificate): if `y ≥ 0`, `Σ_j y_j·A_ji = 0` for every `i` and `Σ y_j·b_j < 0`, no `x` meets all the constraints.
- `sum_mul_pos_of_comb`: Strict constraints `Σ_i A_ji·x_i > 0`: a combination of them with coefficients `≥ 0`, not all `0`, is positive too.
- `sum_mul_nonneg_of_comb`: The same with `≥ 0`.
- `not_forall_pos_of_comb_eq_zero`: If such a combination is `0`, no `x` meets all the strict constraints (the cone is empty).
- `forall_pos_iff_of_comb`: Constraints that are such combinations of others can be dropped: the cone stays the same.

## 7. A quantity known as a formula plus an error

`MechLib/Affine.lean`, 7 statements. You know a quantity `q` only as `|q − A| ≤ e`: a formula `A` and an error bound `e`. These say how the error behaves.

- `abs_add_sub_add_le`: Errors add under addition: `|(q₁ + q₂) − (A₁ + A₂)| ≤ e₁ + e₂`.
- `abs_sub_sub_sub_le`: And under subtraction: `|(q₁ − q₂) − (A₁ − A₂)| ≤ e₁ + e₂`.
- `abs_mul_sub_mul_le`: Multiplying by `k` multiplies the error by `|k|`.
- `le_of_abs_sub_le`: `q ≤ A + e`.
- `ge_of_abs_sub_le`: `A − e ≤ q`.
- `abs_relu_sub_affine_le`: On a range `[l, u]` with `l ≤ 0 ≤ u`, ReLU stays within `−u·l/(2(u−l))` of the straight line with slope `u/(u−l)` through the middle of the gap. This is the best straight-line stand-in for ReLU on that range.
- `abs_relu_sub_le_of_abs_sub_le`: The same when the input is itself only known up to an error `e`: the error after ReLU is the bound above plus `u/(u−l)·e`.

## 8. Convex functions on ranges and boxes

`MechLib/Convexity.lean`, 6 statements. A convex function on a box is largest at a corner. So checking the corners is enough.

- `le_max_of_convexOn_Icc`: A convex function on `[l, u]` is at most the larger of its two end values.
- `min_le_of_concaveOn_Icc`: A concave function on `[l, u]` is at least the smaller of its two end values.
- `box_eq_convexHull`: A box is the convex hull of its corners.
- `exists_corner_ge_of_convexOn`: For a convex function on a box and any point `x` of the box, some corner has a value at least `f(x)`.
- `le_of_convexOn_of_corners`: So if `f ≤ M` at every corner, then `f ≤ M` on the whole box.
- `exists_corner_le_of_concaveOn`: For a concave function, some corner has a value at most `f(x)`.

## 9. Margins: when the winning output stays the winner

`MechLib/Margins.lean`, 6 statements. `y` are the outputs and `c` the index that should win. A margin `m` means `y_c − y_j ≥ m` for every other `j`.

- `lt_of_margin`: A positive margin means `c` wins strictly: `y_j < y_c` for every other `j`.
- `unique_of_margin`: And `c` is the only index with the largest output.
- `lt_of_margin_of_abs_sub_le`: A margin survives a small change: if every output moves by at most `ε` and `2ε < m`, `c` still wins.
- `lt_of_margin_of_spread`: A margin survives an added term `e` if `e_j − e_c ≤ D` for every `j` and `D < m`.
- `margin_add`: Margins add: margin `m₁` in `y` and `m₂` in `e` give margin `m₁ + m₂` in `y + e`.
- `lt_of_lipschitz`: If `c` wins at an input `x₀` with margin `m`, and at `x` every output differs from its value at `x₀` by at most `L·d` with `2·L·d < m`, then `c` wins at `x` too.

## 10. Sizes of matrix-vector products

`MechLib/Norms.lean`, 22 statements. `‖x‖² = Σ x_j²`. These bound `‖Ax‖` using only sums of entries of `A`, which a checker can compute exactly, with no eigenvalues.

- `sq_sum_mul_le`: Cauchy-Schwarz: `(Σ a_j·x_j)² ≤ (Σ a_j²)·(Σ x_j²)`.
- `abs_sum_mul_le_of_abs_le`: If `|x_j| ≤ c` for every `j`: `|Σ a_j·x_j| ≤ (Σ |a_j|)·c`.
- `sq_sum_mul_le_sum_mul_sum_mul_sq`: Cauchy-Schwarz with weights `w_j ≥ 0`: `(Σ w_j·y_j)² ≤ (Σ w_j)·(Σ w_j·y_j²)`.
- `sum_sq_mulVec_le_frobenius`: `‖Ax‖² ≤ (sum of all squared entries of A)·‖x‖²`.
- `sum_sq_mulVec_le_rowSum_mul_colSum`: If every row of `A` has absolute sum at most `R` and every column at most `C`: `‖Ax‖² ≤ R·C·‖x‖²`.
- `quadForm_le_weighted`: `xᵀMx ≤ Σ_j ½·(absolute row sum j + absolute column sum j)·x_j²`.
- `quadForm_le`: If the absolute row sums of `M` are at most `R` and the column sums at most `C`: `xᵀMx ≤ (R + C)/2·‖x‖²`.
- `sum_sq_mulVec_eq_quadForm`: `‖Ax‖² = xᵀ(AᵀA)x`.
- `sum_sq_mulVec_le_of_gram`: If every row of `AᵀA` has absolute sum at most `L`: `‖Ax‖² ≤ L·‖x‖²`.
- `quadForm_nonneg_of_diagDominant`: A symmetric matrix whose every diagonal entry is at least the absolute sum of the rest of its row has `xᵀGx ≥ 0`.
- `sum_sq_mul_le_frobenius`: For a product: the sum of squared entries of `AB` is at most that of `A` times that of `B`.
- `sum_sq_comp_le`: Size bounds multiply: if one map enlarges by at most `a` and another by at most `b`, doing both enlarges by at most `a·b`.
- `sq_sub_le_two_mul_of_sum_sq_le`: If `Σ y_p² ≤ N`, two different entries satisfy `(y_i − y_l)² ≤ 2N`.
- `abs_le_sqrt_of_sum_sq_le`: If `Σ y_p² ≤ N` then `|y_i| ≤ √N`.
- `sub_le_sqrt_of_sum_sq_le`: If `Σ y_p² ≤ N` then `y_i − y_l ≤ √(2N)`.
- `sum_sq_add_le`: Triangle inequality: `‖b + e‖² ≤ (‖b‖ + ‖e‖)²`.
- `sum_sq_add_le_of_le`: If `‖b‖² ≤ β²·N` and `‖e‖² ≤ η²·N` then `‖b + e‖² ≤ (β + η)²·N`.
- `sum_add_mul`: `Σ (b_j + e_j)·x_j = Σ b_j·x_j + Σ e_j·x_j`: a matrix split into a main part and an error part acts as the sum of the two.
- `sub_le_of_split`: If an output is a main part plus an error part, `y = yb + ye`, and `Σ ye_p² ≤ N`: `y_i − y_l ≤ (yb_i − yb_l) + √(2N)`.
- `quadForm_eq_of_ldl`: A factorization `A = L·D·Lᵀ` writes the quadratic form as `xᵀAx = Σ_q D_q·(Σ_j L_jq·x_j)²`.
- `quadForm_nonneg_of_ldl`: So `D ≥ 0` makes it nonnegative: an `LDLᵀ` factorization computed offline is a certificate a checker verifies entry by entry with products and sums.
- `sum_sq_mulVec_le_of_ldl`: The size of a product from such a certificate: if `λI − AᵀA = L·D·Lᵀ` with `D ≥ 0`, then `‖Ax‖² ≤ λ·‖x‖²`, that is `σ₁(A)² ≤ λ`. Tighter than the sums of entries above when the factorization is exact.

## 11. How well a low-rank map can approximate

`MechLib/LowRank.lean`, 2 statements. The lower half of the Eckart-Young theorem, stated without singular values.

- `exists_mem_ne_zero_apply_eq_zero`: If a linear map `B` has rank smaller than the dimension of a subspace `U`, it sends some non-zero vector of `U` to 0.
- `exists_le_norm_sub_apply`: If `A` stretches every vector of `U` by at least `σ`, and `B` has rank smaller than the dimension of `U`, then some non-zero `x` has `‖(A − B)x‖ ≥ σ·‖x‖`. So no map of that rank is closer to `A` than `σ`.

## 12. Symmetry and counting

`MechLib/Symmetry.lean`, 8 statements. When the order of the inputs does not matter, sorted inputs are enough. And how to count inputs by pieces.

- `forall_of_forall_monotone`: If a property of a tuple does not depend on the order of its entries and holds for every sorted tuple, it holds for every tuple.
- `eq_apply_sorted`: A function that ignores the order of its inputs has the same value on a tuple and on its sorted version.
- `apply_eq_of_invariant`: If `f` is unchanged by a transformation `g`, then `f(g(x)) = f(x)` at each `x`. A named form of the assumption, for citing.
- `card_filter_eq_card_sub`: The number of elements with a property is the total minus the number without it.
- `sum_card_le_card_filter`: If non-overlapping pieces of a set contain only elements with a property, their sizes add up to at most the number of elements with that property. This is how a checker's count is shown to be a lower bound.
- `card_filter_eq_sum_card_image`: Counting by symmetry. If maps `f_k` keep a property (the elements of a group acting on the inputs, such as permuting the entries or shifting an image) and `R` holds one input from each class `{f_k(r)}`, the inputs with the property number the class sizes of the representatives that have it.
- `sum_card_image_le_card_filter`: The lower bound a checker can use: representatives of distinct classes that have the property count at least the total size of their classes.
- `card_image_eq_card_of_injective`: A class on which the maps give distinct images has as many members as there are maps (`n!` for `n` distinct numbers and all their permutations).

## 13. Waves over a whole period

`MechLib/Fourier.lean`, 5 statements. Sums of cosines over `k = 0 … n−1`, for networks that compute with waves (modular arithmetic).

- `sum_cos_period_eq_zero`: A cosine wave sums to zero over whole periods: `Σ_k cos(2π·m·k/n + b) = 0` when `n` does not divide `m`.
- `cos_mul_cos`: `cos x · cos y = (cos(x − y) + cos(x + y))/2`.
- `sin_mul_sin`: `sin x · sin y = (cos(x − y) − cos(x + y))/2`.
- `sin_mul_cos`: `sin x · cos y = (sin(x + y) + sin(x − y))/2`.
- `sum_cos_sq_period`: `Σ_k cos²(2π·m·k/n + b) = n/2` when `n` does not divide `2m`.

## 14. Probabilities of events, through pieces

`MechLib/Events.lean`, 9 statements. For any distribution. What a proof can say about the probability of an event from pieces it understands.

- `sum_measure_le_of_subset`: Pieces inside an event: if non-overlapping measurable pieces each lie inside the event `A`, their probabilities add up to at most `P(A)`. `A` itself need not be measurable.
- `measure_add_sum_measure_le_of_disjoint`: Pieces outside an event: if non-overlapping measurable pieces each miss `A`, then `P(A)` plus their probabilities is at most 1 (the total).
- `measure_univ_le_add_sum_compl`: The union bound in the form a correctness proof uses: if all the conditions `A_j` together imply `C`, then `1 ≤ P(C) + Σ_j P(A_j fails)`.
- `one_sub_sum_le_measureReal`: The same in real numbers: `P(C) ≥ 1 − Σ_j P(A_j fails)`. With `A_j` "the margin against competitor `j` is positive": the chance of a correct answer is at least one minus the chances of the single failures.
- `measureReal_union_three`: Inclusion and exclusion for three sets: `P(A∪B∪C) = P(A)+P(B)+P(C) − P(A∩B) − P(A∩C) − P(B∩C) + P(A∩B∩C)`.
- `map_comp_perm_pi`: Independent coordinates with one law: shuffling the coordinates does not change their joint law.
- `measure_strictMono_comp_perm`: If shuffling does not change the law and ties have probability 0, each of the `n!` orderings of the coordinates has probability `1/n!`.
- `measure_eq_card_mul_measure_inter`: Probability by symmetry: if finitely many maps keep the law and an event, and the sets `{x : f_k(x) ∈ D}` do not overlap and cover all inputs but a null set (`D` is a fundamental domain), the event has the number of maps times its probability inside `D`.
- `measure_eq_factorial_mul_measure_inter_strictMono`: For coordinates whose law does not change under shuffling and without ties, an event that does not depend on the order has `n!` times the probability of its part with increasing coordinates.

## 15. Normal inputs through a linear layer

`MechLib/GaussianLinear.lean`, 15 statements. Inputs `x_i` independent and normal, `x_i ~ N(m_i, v_i)`; standard means `m_i = 0`, `v_i = 1`. `Φ` is the standard normal distribution function of section 3, and `‖w‖ = √(Σ w_i²)`.

- `hasLaw_sum_mul_gaussianReal`: A weighted sum of independent normal numbers is normal: `Σ w_i x_i ~ N(Σ w_i m_i, Σ w_i² v_i)` (over any set of coordinates).
- `pi_gaussianReal_map_sum_mul`: The same over all coordinates, as an equality of laws.
- `stdGaussianPi_map_sum_mul`: Standard inputs: `Σ w_i x_i ~ N(0, ‖w‖²)`.
- `gaussianReal_real_Iic`: For `X ~ N(m, v)` with `v ≠ 0`: `P(X ≤ t) = Φ((t − m)/√v)`.
- `pi_gaussianReal_real_sum_mul_le`: A half-space: `P(Σ w_i x_i ≤ t) = Φ((t − Σ w_i m_i)/√(Σ w_i² v_i))`, when that variance is not 0.
- `sum_sq_ne_zero_of_ne_zero`: A vector `w ≠ 0` has `Σ w_i² ≠ 0`.
- `stdGaussianPi_real_sum_mul_le`: Standard inputs and `w ≠ 0`: `P(Σ w_i x_i ≤ t) = Φ(t/‖w‖)`.
- `pi_gaussianReal_sum_mul_eq`: A hyperplane `Σ w_i x_i = t` has probability 0 when the variance is not 0.
- `stdGaussianPi_sum_mul_eq`: The same for standard inputs and `w ≠ 0`. So strict and non-strict inequalities give the same probabilities.
- `normalCdf_neg`: `Φ(−x) = 1 − Φ(x)`.
- `normalCdf_zero`: `Φ(0) = 1/2`.
- `stdGaussianPi_real_lt_sum_mul`: The open side: `P(t < Σ w_i x_i) = 1 − Φ(t/‖w‖)`.
- `stdGaussianPi_real_sum_mul_pos`: A half-space through the origin has probability 1/2.
- `stdGaussianPi_real_relu_eq_zero`: A unit `ReLU(Σ w_i x_i + b)` is 0 with probability `Φ(−b/‖w‖)`.
- `stdGaussianPi_strictMono_comp_perm`: Each of the `n!` orderings of `n` independent standard normal numbers has probability `1/n!`.

## 16. Means, variances and one-sided tails

`MechLib/Moments.lean`, 11 statements. For any distribution. A margin's mean and variance turn into a certified bound on the chance of an error.

- `cantelli`: Cantelli's inequality: `P(X ≥ E[X] + t) ≤ Var(X)/(Var(X) + t²)` for `t > 0`. Sharper than Chebyshev for one side.
- `cantelli_lower`: The lower tail: `P(X ≤ E[X] − t) ≤ Var(X)/(Var(X) + t²)`.
- `measureReal_nonpos_le_of_integral_pos`: A margin `M` with `E[M] > 0` is at most 0 with probability at most `Var(M)/(Var(M) + E[M]²)`.
- `variance_comp_le_of_lipschitzWith`: A function that stretches distances by at most `L` multiplies the variance by at most `L²`: `Var(f(X)) ≤ L²·Var(X)`.
- `lipschitzWith_relu`: ReLU stretches distances by at most 1.
- `variance_relu_le`: So `Var(ReLU(X)) ≤ Var(X)`.
- `relu_integral_le_integral_relu`: Jensen for ReLU: `ReLU(E[X]) ≤ E[ReLU(X)]`.
- `integral_mul_integral_le_integral_mul`: Chebyshev's integral inequality: two bounded functions ordered alike (both increasing, both decreasing, or both decreasing in `|x|`) have `E[f]·E[g] ≤ E[f g]`.
- `measureReal_prod_eq_integral`: The probability of a set under a product of two laws is the mean probability of its slices.
- `sq_integral_div_le_measureReal_pos`: Cantelli in moments alone: a margin with a positive mean is positive with probability at least `E[M]²/E[M²]`.
- `div_le_measureReal_pos_of_moments`: The same with rational ends: a mean at least `m > 0` and a second moment at most `Q` give `P(M > 0) ≥ m²/Q`.

## 17. The normal density, moments through ReLU and brackets for Φ

`MechLib/NormalDensity.lean`, 34 statements. `φ(z) = exp(−z²/2)/√(2π)` is the standard normal density and `Φ` its distribution function (section 3).

- `gaussianPDFReal_le`: The density is at most `1/√(2π)`.
- `normalCdf_sub_le`: So `Φ` grows slowly: `Φ(b) − Φ(a) ≤ (b − a)/√(2π)` for `a ≤ b`.
- `normalPdf`: Definition: `φ(z) = exp(−z²/2)/√(2π)`.
- `normalPdf_def`: The formula for `φ`.
- `normalPdf_eq_gaussianPDFReal`: `φ` is Mathlib's density of `N(0, 1)`.
- `normalPdf_nonneg`: `φ(z) ≥ 0`.
- `normalPdf_neg`: `φ(−z) = φ(z)`.
- `normalPdf_zero`: `φ(0) = 1/√(2π)`.
- `continuous_normalPdf`: `φ` is continuous.
- `hasDerivAt_neg_normalPdf`: The derivative of `−φ(z)` is `z φ(z)`.
- `integrable_mul_normalPdf`: `z φ(z)` is integrable.
- `integrable_normalPdf`: `φ` is integrable.
- `integrable_sq_mul_normalPdf`: `z² φ(z)` is integrable.
- `tendsto_normalPdf_atTop`: `φ(z) → 0` as `z → ∞`.
- `integral_Ioi_mul_normalPdf`: The integral of `z φ(z)` from `a` to infinity is `φ(a)`.
- `integral_Ioi_normalPdf`: The integral of `φ` from `a` to infinity is `Φ(−a)`.
- `integral_Ioi_sq_mul_normalPdf`: The integral of `z² φ(z)` from `a` to infinity is `a φ(a) + Φ(−a)`.
- `gaussianReal_eq_map_std`: `N(m, v)` is the law of `√v·z + m` for a standard normal `z`.
- `integral_relu_gaussianReal`: For `X ~ N(m, v)` with `v ≠ 0` and `σ = √v`: `E[ReLU(X)] = σ φ(m/σ) + m Φ(m/σ)`. The mean of a unit after ReLU when its input is normal.
- `integral_relu_sq_gaussianReal`: `E[ReLU(X)²] = (m² + v) Φ(m/σ) + m σ φ(m/σ)`. With the mean, this gives the variance after ReLU.
- `exp_neg_le_one_sub_add_sq_div_two`: `exp(−u) ≤ 1 − u + u²/2` for `u ≥ 0`.
- `normalCdf_ge_taylor`: A rational lower bracket near 0: `Φ(t) ≥ 1/2 + (t − t³/6) φ(0)` for `t ≥ 0`.
- `normalCdf_le_taylor`: The upper bracket: `Φ(t) ≤ 1/2 + (t − t³/6 + t⁵/40) φ(0)` for `t ≥ 0`. With `√(2π)` bracketed (section 19), both sides are rational.
- `one_sub_normalCdf_le_normalPdf_div`: Mills: the tail beyond `t > 0` has probability at most `φ(t)/t`.
- `mul_normalPdf_div_le_one_sub_normalCdf`: Gordon: the tail beyond `t > 0` has probability at least `t φ(t)/(1 + t²)`. With Mills' bound it brackets the tail for every `t > 0`.
- `normalCdf_sub_eq_integral`: `Φ(b) − Φ(a)` is the integral of `φ` from `a` to `b`.
- `normalPdf_le_normalPdf`: `φ` decreases on `[0, ∞)`.
- `normalCdf_sub_le_mul_normalPdf`: On `[a, b]` with `a ≥ 0`: `Φ(b) − Φ(a) ≤ (b − a)·φ(a)`.
- `mul_normalPdf_le_normalCdf_sub`: and `(b − a)·φ(b) ≤ Φ(b) − Φ(a)`. Cutting an interval into pieces brackets `Φ` anywhere by rationals, given rational brackets for `exp` (Mathlib's `Real.exp_bound`).
- `normalCdf_sub_le_mul_normalPdf_of_nonpos`: On `[a, b]` with `b ≤ 0`: `Φ(b) − Φ(a) ≤ (b − a)·φ(b)`.
- `mul_normalPdf_le_normalCdf_sub_of_nonpos`: and `(b − a)·φ(a) ≤ Φ(b) − Φ(a)`.
- `normalPdf_le_of_abs_le`: `φ` is larger nearer 0: `|y| ≤ |x|` gives `φ(x) ≤ φ(y)`.
- `normalCdf_window_antitone`: A window of width `2c` catches less of the normal law the farther its centre is from 0: `Φ(c − m) − Φ(−c − m)` decreases in `m ≥ 0`.
- `gaussianReal_real_abs_add_le_anti`: For `Z ~ N(0, v)` (`v = 0` allowed): `P(|m + Z| ≤ c)` decreases in `|m|`.

## 18. Thin slabs and near ties under normal inputs

`MechLib/GaussianSlabs.lean`, 5 statements. Independent standard normal inputs. Few inputs lie near a hyperplane, and that is where a proof about a network usually fails: near the threshold of a unit, or near a tie.

- `stdGaussianPi_real_abs_sub_le`: A slab of half-width `t` around a hyperplane: `P(|Σ w_i x_i − b| ≤ t) ≤ 2t/(‖w‖ √(2π))` for `w ≠ 0`.
- `stdGaussianPi_real_exists_slab_le`: Several slabs: the chance of being in at least one is at most the sum of these bounds.
- `stdGaussianPi_real_exists_close_le`: Near ties: for a set `s` of pairs of different coordinates, the chance that some pair has `|x_i − x_j| ≤ t` is at most `|s|·t/√π`.
- `stdGaussianPi_real_abs_le_mul_norm_le`: A slab relative to the size of the input: `P(|w·x| ≤ t‖x‖) ≤ 2t√(ns)/(‖w‖√(2π)) + (√(s e^(1−s)))ⁿ` for `s ≥ 1`, with `n` inputs. The second term bounds `P(‖x‖² ≥ ns)` (section 20).
- `stdGaussianPi_real_exists_close_mul_norm_le`: Near ties relative to the size: `P(some pair has |x_i − x_j| ≤ t‖x‖) ≤ |s|·t√(ns)/√π + (√(s e^(1−s)))ⁿ`.

## 19. Rational brackets for arcsin, sine, cosine and √(2π)

`MechLib/TrigBounds.lean`, 10 statements. A checker computes with rationals, so it needs rational bounds on these. Exact probabilities of wedges and cones (section 25) are arcsines over `π`. Mathlib brackets `π` itself (`Real.pi_gt_d6`, `Real.pi_lt_d6` and finer).

- `cos_le_one_sub_sq_div_two_add`: `cos x ≤ 1 − x²/2 + x⁴/24`.
- `sin_le_sub_cube_add`: `sin x ≤ x − x³/6 + x⁵/120` for `x ≥ 0`.
- `le_arcsin_of_poly_le`: A rational lower bound for an arcsine: if `0 ≤ r ≤ 3/2` and `r − r³/6 + r⁵/120 ≤ x ≤ 1`, then `r ≤ arcsin x`.
- `arcsin_le_of_le_poly`: An upper bound: if `0 ≤ r ≤ 3/2` and `−1 ≤ x ≤ r − r³/6`, then `arcsin x ≤ r`.
- `sqrt_two_pi_bounds`: `2.5066 < √(2π) < 2.5067`.
- `le_cos_iff_mem_Icc_arccos`: For `0 < c ≤ 1` and an angle `θ` between `−π` and `π`: `cos θ ≥ c` exactly when `|θ| ≤ arccos c`.
- `ArcsinCert`: A test a checker can run with additions, products and comparisons, no square root: that `s` is below the arcsine of the correlation `d/(√p·√q)`. For `s ≥ 0`: `d ≥ 0` and `(s − s³/6 + s⁵/120)²·p·q ≤ d²`; for `s < 0`: `d ≥ 0`, or `d² ≤ (r − r³/6)²·p·q` with `r = −s`.
- `le_arcsin_of_cert`: The test passed gives `s ≤ arcsin(d/(√p·√q))`, when `d² ≤ p·q`.
- `le_arcsin_corr_of_cert`: For vectors: `s ≤ arcsin(ρ_uv)`, with `d = u·v`, `p = ‖u‖²`, `q = ‖v‖²` (Cauchy-Schwarz gives `d² ≤ p·q`). For an upper end, test `−s` against `−d`.
- `div_four_pi_ge`: `π` out of a quotient: `S/(4·3.141593)` for `S ≥ 0`, `S/(4·3.141592)` for `S < 0`, is at most `S/(4π)`.

## 20. The size of a normal vector

`MechLib/ChiSquare.lean`, 12 statements. Independent standard normal inputs, `n` of them. `‖x‖² = Σ x_i²` has the chi-square law with `n` degrees of freedom; its mean is `n`.

- `integrable_exp_mul_sq_gaussianReal`: For a standard normal `Z` and `l < 1/2`, `exp(l Z²)` has a finite mean.
- `integral_exp_mul_sq_gaussianReal`: That mean is `1/√(1 − 2l)`.
- `integrable_exp_mul_sum_sq_stdGaussianPi`: The same for `exp(l Σ x_i²)`.
- `integral_exp_mul_sum_sq_stdGaussianPi`: Its mean is `(1/√(1 − 2l))ⁿ`.
- `stdGaussianPi_real_sum_sq_ge_le`: The upper tail: `P(‖x‖² ≥ ns) ≤ (√(s e^(1−s)))ⁿ` for `s ≥ 1`. For `n = 10`: `P(‖x‖² ≥ 30) ≤ 0.0111`.
- `stdGaussianPi_real_sum_sq_le_le`: The lower tail: `P(‖x‖² ≤ ns) ≤ (√(s e^(1−s)))ⁿ` for `0 < s ≤ 1`.
- `gaussianReal_prod_sq_add_sq_le`: In two dimensions exactly: `P(x₁² + x₂² ≤ s) = 1 − e^(−s/2)` for `s ≥ 0`.
- `setIntegral_Ici_exp_neg_mul_sq_gaussianReal`: For a standard normal `Z` and `k ≥ 0`: `E[e^(−kZ²); Z ≥ 0] = 1/(2√(1 + 2k))`.
- `gaussianReal_real_Ici_zero`: `P(Z ≥ 0) = 1/2`.
- `stdGaussianPi_eq_withDensity`: Independent standard normal coordinates have the density `∏ φ(x_i)` with respect to volume.
- `volume_sum_sq_le`: The ball `Σ x_i² ≤ s` in `n` dimensions has volume `(√s)ⁿ π^(n/2) / Γ(n/2 + 1)`.
- `Gamma_add_half_div_Gamma_add_one`: `Γ(j + 1/2) / Γ(j + 1) = √π · C(2j, j) / 4^j`.

## 21. Mean plus difference (a shortcut of Gross et al.)

`MechLib/MeanDiff.lean`, 12 statements. To bound `f(x,y) + g(y,z)` over all triples `(x,y,z)` you would need three nested loops. With a summary `h(y)` of `f`, such as its mean over `x`, two loops over pairs are enough.

- `le_add_of_summary`: If `a ≤ h(y) + g(y,z)` for all `y,z` and `b ≤ f(x,y) − h(y)` for all `x,y`, then `a + b ≤ f(x,y) + g(y,z)` for all triples.
- `add_le_add_of_summary`: The same as an upper bound.
- `abs_sub_le_of_summary`: If `|f(x,y) − h(y)| ≤ ε` everywhere, replacing `f` by its summary `h` changes the sum by at most `ε`.
- `mean`: Definition: the average of `f` over a finite set.
- `mean_def`: `mean = (Σ f(x)) / (number of x)`.
- `mean_le`: If every value is at most `M`, so is the mean.
- `le_mean`: If every value is at least `m`, so is the mean.
- `sum_sub_mean`: The differences from the mean sum to 0.
- `exists_le_mean`: Some value is at most the mean.
- `exists_mean_le`: Some value is at least the mean.
- `le_add_of_mean`: The first lemma with the summary chosen as the mean of `f` over `x`.
- `add_le_add_of_mean`: The upper bound with the mean as the summary.

## 22. Row spread through a product (a shortcut of Gross et al.)

`MechLib/RowSpread.lean`, 7 statements. The spread of a row is the largest difference between two of its entries. These bound the spread of a row of a product `A·B` without computing the product.

- `abs_sub_le_of_spread`: If `u_i − u_j ≤ D` for all `i, j` then `|u_i − u_j| ≤ D`.
- `spread_le_two_mul_of_abs_le`: If every entry has `|u_i| ≤ c`, the spread is at most `2c`.
- `sum_mul_sub_le_sum_abs_mul`: The core: if row `k` of `B` has spread at most `D_k`, then for a vector `a`: `(aB)_i − (aB)_j ≤ Σ_k |a_k|·D_k`.
- `sum_mul_sub_le_of_summary`: The same after taking a summary row `H` out of `a` first: the spread is at most the spread of `HB` plus `Σ_k |a_k − H_k|·D_k`. This combines row spread with mean plus difference.
- `spread_mul`: For a whole matrix `A`: if `Σ_k |A_rk|·D_k ≤ E` for every row `r`, every row of `AB` has spread at most `E`.
- `spread_add`: The spread of a sum is at most the sum of the spreads.
- `spread_smul`: Multiplying a row by `c` multiplies its spread by at most `|c|`.

## 23. Which arrangement is the worst case (a shortcut of Gross et al.)

`MechLib/Rearrange.lean`, 7 statements. A weighted average `Σ p_k·v_k` with weights `p` on positions and values `v`. These say which arrangement of the values makes it largest or smallest, so that only extreme arrangements need checking.

- `sum_mul_swap_sub`: Swapping the values at positions `i` and `j` changes the sum by exactly `(p_i − p_j)·(v_j − v_i)`.
- `sum_mul_le_sum_mul_swap`: So moving the larger value to the position with the larger weight does not lower the sum.
- `twoPointAverage_eq`: An average of two values: `(a·v₁ + b·v₂)/(a + b) = v₂ + (v₁ − v₂)·a/(a + b)`.
- `twoPointAverage_le_of_shift`: Giving more weight to the larger of two values, and less to the smaller, does not lower their average.
- `sum_le_sum_of_threshold`: Among all sets of positions of a given size, the set with the largest weights has the largest total weight.
- `sum_ge_sum_of_threshold`: And the set with the smallest weights has the smallest total.
- `twoKindAverage_le_of_threshold`: With two kinds of items, a better and a worse one, the weighted average is largest when the better kind sits on the positions with the largest weights.

## 24. Positively homogeneous maps and cones (close to the real-input networks)

`MechLib/Homogeneous.lean`, 30 statements. A map is positively homogeneous when scaling its input by `c > 0` scales its output by `c`. A ReLU network without biases is. A cone is a set that keeps `c·x` whenever it keeps `x` and `c > 0`.

- `PosHomogeneous`: Definition: `f(c·x) = c·f(x)` for every `c > 0`.
- `IsPosCone`: Definition: a set that contains `c·x` whenever it contains `x` and `c > 0`.
- `posHomogeneous_linearMap`: Linear maps are positively homogeneous.
- `posHomogeneous_id`: The identity is.
- `posHomogeneous_zero`: The zero map is.
- `PosHomogeneous.comp`: A composition of two such maps is.
- `PosHomogeneous.add`: A sum of two is.
- `PosHomogeneous.sub`: A difference of two is.
- `PosHomogeneous.const_smul`: A constant multiple of one is.
- `PosHomogeneous.sum`: A finite sum of them is.
- `PosHomogeneous.pi`: Several such real functions side by side, as one vector-valued map, are.
- `PosHomogeneous.apply`: One coordinate of such a vector-valued map is.
- `posHomogeneous_relu`: ReLU is: `ReLU(c·x) = c·ReLU(x)` for `c > 0`.
- `posHomogeneous_pi_relu`: ReLU on every coordinate is.
- `PosHomogeneous.relu`: ReLU after such a map is.
- `PosHomogeneous.max`: The larger of two such real functions is.
- `PosHomogeneous.min`: The smaller of two is.
- `isPosCone_univ`: The whole space is a cone.
- `isPosCone_empty`: The empty set is a cone.
- `IsPosCone.inter`: The intersection of two cones is a cone.
- `IsPosCone.union`: The union of two cones is a cone.
- `IsPosCone.iInter`: The intersection of any family of cones is a cone.
- `IsPosCone.iUnion`: The union of any family of cones is a cone.
- `IsPosCone.compl`: The complement of a cone is a cone.
- `IsPosCone.preimage`: The inputs a positively homogeneous map sends into a cone form a cone.
- `isPosCone_setOf_lt`: The inputs where one positively homogeneous real function is below another form a cone.
- `isPosCone_setOf_le`: The same with "at most".
- `smul_lt_smul_iff_of_pos`: Scaling by `c > 0` keeps which coordinate is larger than which.
- `order_invariant_smul`: So a decision that depends only on the order of the outputs (an argmax, a sort) does not change when the outputs are scaled by `c > 0`.
- `isPosCone_setOf_eq`: If the network is positively homogeneous, its decision ignores scaling of the outputs, and the true label ignores scaling of the inputs, then the inputs it gets right form a cone.

## 25. Normal inputs: symmetries, wedges and cones (close to the real-input networks)

`MechLib/GaussianCones.lean`, 21 statements. Inputs: independent standard normal numbers. For nonzero `u, v`, `ρ_uv = Σ u_i v_i / (‖u‖·‖v‖)` is the cosine of the angle between them.

- `pi_gaussianReal_map_neg`: Flipping the sign of every coordinate does not change the law (centred normal coordinates).
- `stdGaussianPi_map_orthonormal`: Projections of the input on orthonormal directions are again independent standard normal numbers. With as many directions as coordinates, this is invariance under rotations.
- `gaussianReal_prod_cone`: In the plane the direction of a standard normal point is uniform: a set that, seen from the origin, takes the directions with angle in `I` has probability `length(I)/(2π)`.
- `gaussianReal_prod_wedge`: A wedge of opening `π − α` (for `0 ≤ α ≤ π`) has probability `(π − α)/(2π)`.
- `stdGaussianPi_real_wedge`: Two half-spaces through the origin, in any dimension (Sheppard's formula): `P(u·x > 0 and v·x > 0) = (π − θ)/(2π)`, where `θ = arccos(ρ_uv)` is the angle between `u` and `v`.
- `stdGaussianPi_real_wedge_arcsin`: The same written as `1/4 + arcsin(ρ_uv)/(2π)`.
- `stdGaussianPi_real_three`: Three half-spaces through the origin: `P(u·x > 0, v·x > 0, w·x > 0) = 1/8 + (arcsin ρ_uv + arcsin ρ_uw + arcsin ρ_vw)/(4π)`. In three dimensions every pointed polyhedral cone is a union of such pieces, so with section 14 its probability can be computed or bounded exactly.
- `integral_relu_mul_relu_prod`: Two ReLU units in the plane: `E[ReLU(X)·ReLU(cos α·X + sin α·Y)] = (sin α + (π − α)·cos α)/(2π)` for `0 ≤ α ≤ π`.
- `integral_relu_mul_relu_stdGaussianPi`: Two ReLU units in any dimension (the arc-cosine kernel): `E[ReLU(u·x)·ReLU(v·x)] = (√(‖u‖²‖v‖² − (u·v)²) + (π − θ)·(u·v))/(2π)`, that is `‖u‖‖v‖(sin θ + (π − θ)·cos θ)/(2π)` with `θ` the angle between `u` and `v`: the exact covariances of a ReLU layer under normal inputs.
- `stdGaussianPi_split`: Splitting by a plane through the origin: `P(S) = P(S and w·x > 0) + P(S and w·x < 0)` for `w ≠ 0` and any set `S`.
- `stdGaussianPi_real_split`: The same in real numbers.
- `stdGaussianPi_real_forall_pos_of_three`: A cone cut by many half-spaces through the origin, all but three of them combinations of those three with coefficients `≥ 0` (section 6), has the probability of the three. With the split above, every cone in three dimensions comes apart into such pieces.
- `stdGaussianPi_cone_eq_volume_div`: A cone's probability is its share of the ball: `P(x ∈ C) = vol(C ∩ B)/vol(B)` for any measurable cone `C`, `B` the unit ball.
- `le_stdGaussianPi_real_three`: Three half-spaces from below by certificates: if `ArcsinCert` holds for the three pairs with angles `s₁, s₂, s₃`, the probability is at least `1/8 + (s₁ + s₂ + s₃)/(4π)`.
- `le_stdGaussianPi_real_three_rat`: The same with a rational in place of `π` (section 19): a lower bound a checker can compute exactly.
- `le_stdGaussianPi_real_forall_pos_of_three_rat`: The same for a cone of more half-spaces whose other rows follow from three (section 6).
- `integral_relu_stdGaussianPi`: One ReLU unit: `E[ReLU(u·x)] = ‖u‖/√(2π)`.
- `le_integral_relu_stdGaussianPi`: With a rational below `‖u‖` (by its square): `E[ReLU(u·x)] ≥ r/2.5067`.
- `integral_relu_stdGaussianPi_le`: With a rational above: `E[ReLU(u·x)] ≤ R/2.5066`.
- `integral_relu_mul_relu_stdGaussianPi_arcsin`: The arc-cosine kernel with `arcsin` in place of `arccos`: `(u·v)/4 + (√(‖u‖²‖v‖² − (u·v)²) + arcsin(ρ_uv)·(u·v))/(2π)`.
- `integral_relu_mul_relu_stdGaussianPi_mem`: The kernel between two rationals, from tests a checker can run: bounds on the square root by squares, on `arcsin ρ_uv` by `ArcsinCert`, and rationals in place of `π`. With section 16, bounds on the first two moments of a margin of a ReLU layer bound the chance that it is positive.

## 26. The top two of exchangeable numbers (close to the real-input networks)

`MechLib/OrderStatistics.lean`, 7 statements. Which two positions hold the largest values. Close to the networks whose label is a position by size, so `mechlib` leaves it out.

- `IsTopTwo`: Definition: position `i` holds the largest coordinate and `j` the second largest, both strictly.
- `isTopTwo_comp_perm`: Relabelling the positions relabels the top two.
- `IsTopTwo.unique`: The top two are unique.
- `exists_isTopTwo`: With no ties and at least two coordinates, the top two exist.
- `measure_isTopTwo`: If shuffling the coordinates does not change the law and ties have probability 0, each ordered pair `i ≠ j` is the top two with probability `1/(n(n − 1))`.
- `stdGaussianPi_tie_null`: For independent standard normal numbers, a tie `x_i = x_j` has probability 0.
- `stdGaussianPi_isTopTwo`: So for them each ordered pair is the top two with probability `1/(n(n − 1))`: `1/6` for three numbers, `1/90` for ten.

## 27. Caps of directions inside cones (close to the real-input networks)

`MechLib/GaussianCaps.lean`, 12 statements. For a unit vector `u` and `0 < c`, the cap is the set of `x ≠ 0` with `c‖x‖ ≤ u·x`: the directions within the angle `arccos c` of `u`. If a cap lies inside the inputs a network gets right, the cap's probability bounds the accuracy from below. Below, `P_d(c)` is that probability in `d` dimensions, under independent standard normal coordinates, for `0 < c ≤ 1`; in three dimensions it is `(1 − c)/2`.

- `sq_sum_mul_le_of_unit`: Cauchy and Schwarz with a unit vector: `(w·u)² ≤ ‖w‖²`.
- `sum_mul_pos_of_mem_cap`: The cap lies in the half-space `w·x > 0` when `w·u > 0` and `(1 − c²)‖w‖² < (w·u)²`. Both conditions are rational in `u`, `w` and `c²`.
- `cap_subset_setOf_forall_pos`: So it lies in the cone where `w_k·x > 0` for every `k`, when each `w_k` meets the two conditions.
- `stdGaussianPi_fin_three_cap`: In three dimensions, around the first axis: `P(c‖x‖ ≤ x₀) = (1 − c)/2` for `0 < c ≤ 1` (Archimedes: on the sphere, the height is uniform on `[−1, 1]`).
- `stdGaussianPi_fin_three_cap_unit`: The same around any unit vector `u`: `P(c‖x‖ ≤ u·x) = (1 − c)/2`.
- `lintegral_cap_exp_eq`: The integral that links caps two dimensions apart (a step of the next statement).
- `stdGaussianPi_real_cap_add_two`: Two dimensions up, for `d ≥ 2`: `P_(d+2)(c) = P_d(c) − c (1 − c²)^((d−1)/2) Γ(d/2) / (2√π Γ((d+1)/2))`.
- `stdGaussianPi_fin_two_cap`: In two dimensions: `P_2(c) = arccos(c)/π`.
- `stdGaussianPi_real_fin_odd_cap`: Odd dimensions `d = 2m + 3`: `P_d(c) = 1/2 − (c/2) Σ_(j ≤ m) C(2j, j)/4^j · (1 − c²)^j`.
- `stdGaussianPi_real_fin_even_cap`: Even dimensions `d = 2m + 2`: `P_d(c) = arccos(c)/π − (c/π) Σ_(j < m) 4^j/((2j + 1) C(2j, j)) · (1 − c²)^(j + 1/2)`.
- `stdGaussianPi_cap_unit_eq`: In any dimension, the cap around a unit vector `u` has the probability of the cap around the first axis.
- `stdGaussianPi_real_fin_ten_cap`: Ten dimensions written out, with `s = 1 − c²`: `P_10(c) = arccos(c)/π − (c/π)(√s + (2/3)s√s + (8/15)s²√s + (16/35)s³√s)`. With rational brackets for arccos and square roots, every term can be bracketed by rationals.

## 28. Half-spaces and slabs positively correlated: Harris, Slepian and Šidák (close to the real-input networks)

`MechLib/GaussianOrthants.lean`, 3 statements. Independent standard normal inputs.

- `stdGaussianPi_real_halfspace_mul_le_inter`: Harris along a direction: if a set `E` grows in the direction of a unit vector `u` (moving a point of `E` along `u` keeps it in `E`), then `P(b ≤ u·x)·P(E) ≤ P(b ≤ u·x and x ∈ E)`.
- `stdGaussianPi_real_prod_le_forall`: Slepian's inequality for upper orthants (Pitt): if the directions `w_j` have pairwise nonnegative inner products, then `∏_j P(w_j·x ≥ b_j) ≤ P(w_j·x ≥ b_j for every j)`, for any thresholds. With all `b_j = 0` and nonzero `w_j`, a cone cut out by `k` such half-spaces has probability at least `2^(−k)`.
- `stdGaussianPi_real_slab_mul_le_inter`: Šidák for two slabs: for a unit vector `u`, any direction `v` and any widths `a`, `c`: `P(|u·x| ≤ a)·P(|v·x| ≤ c) ≤ P(|u·x| ≤ a and |v·x| ≤ c)`, whatever the angle between `u` and `v`. Knowing that one weighted sum is small makes it no less likely that another is small.

## 29. Concentration of Lipschitz functions under normal inputs

`MechLib/Concentration.lean`, 20 statements. Independent standard normal inputs `x`, `n` of them, and `f` that is `L`-Lipschitz for the Euclidean distance: `|f(x) − f(y)| ≤ L‖x − y‖`. The last four statements are the result; the others are its steps, each usable alone.

- `stdGaussianPi_prod_map_rotate`: A pair of independent standard normal vectors keeps its law under the rotation `(x, y) ↦ (x sin θ + y cos θ, x cos θ − y sin θ)`.
- `integral_exp_sum_mul_stdGaussianPi`: `E[exp(Σ c_i y_i)] = exp(Σ c_i²/2)`.
- `abs_fderiv_apply_le_of_lipschitz`: Where `f` is differentiable, `|Df(x) v| ≤ L‖v‖`.
- `sum_sq_fderiv_le_of_lipschitz`: So the derivative's coefficients `c_i = Df(x) e_i` have `Σ c_i² ≤ L²`.
- `lipschitzWith_of_lipschitz_euclidean`: `f` is Lipschitz for the largest coordinate too, with constant `L√n`.
- `ae_differentiableAt_of_lipschitz`: Rademacher: `f` is differentiable at almost every normal input.
- `integrable_exp_mul_of_lipschitz`: `E[exp(a f)]` is finite for every `a`.
- `lipschitzWith_path`: Along the path `θ ↦ x sin θ + y cos θ`, `f` is Lipschitz in `θ`.
- `sub_eq_integral_deriv_path`: `f(x) − f(y)` is the integral over `[0, π/2]` of the derivative along that path.
- `hasDerivAt_path`: Where `f` is differentiable, that derivative is `Df(x sin θ + y cos θ)(x cos θ − y sin θ)`.
- `ofReal_exp_mul_sub_le_path`: Jensen along the path: `exp(λ(f(x) − f(y)))` is at most the average over the angle of `exp(λ(π/2)·derivative)`.
- `fderiv_apply_eq_sum`: A derivative in coordinates: `Df(x) v = Σ v_i Df(x) e_i`.
- `measurable_fderiv_apply_prod`: `(x, v) ↦ Df(x) v` is measurable.
- `lintegral_exp_fderiv_le`: For a normal `y` and any `x`: `E[exp(a Df(x) y)] ≤ exp(a²L²/2)`.
- `lintegral_prod_exp_fderiv_le`: The same for an independent pair `(x, y)`.
- `lintegral_exp_deriv_path_eq`: At each angle, the derivative along the path has the law of `Df(x) y`.
- `integral_exp_mul_sub_integral_le_of_lipschitz`: Maurey and Pisier: `E[exp(λ(f − E f))] ≤ exp(λ²π²L²/8)` for every `λ`.
- `stdGaussianPi_real_le_sub_integral_le_of_lipschitz`: The upper tail: `P(f − E f ≥ t) ≤ exp(−2t²/(π²L²))` for `t ≥ 0`. No dimension enters.
- `stdGaussianPi_real_sub_integral_le_neg_le_of_lipschitz`: The lower tail, with the same bound.
- `stdGaussianPi_real_le_abs_sub_integral_le_of_lipschitz`: Both tails: `P(|f − E f| ≥ t) ≤ 2 exp(−2t²/(π²L²))`. A network's output is Lipschitz with `L` at most the product of its layers' operator norms (section 10).

## 30. LayerNorm and RMSNorm

`MechLib/Normalization.lean`, 19 statements. For a vector `x` of `n` numbers: `RMSNorm(x)_i = x_i / √(m + ε)` with `m` the mean of the squares, and `LayerNorm(x)_i = (x_i − c)/√(v + ε)` with `c` the mean and `v` the mean of the squared deviations (no gain or bias).

- `rmsNorm`: Definition of RMSNorm.
- `layerNorm`: Definition of LayerNorm.
- `rmsNorm_def`: The definition as an equation.
- `layerNorm_eq_rmsNorm`: LayerNorm is RMSNorm of the centred vector `x − c`.
- `sum_center_eq_zero`: The centred vector sums to zero.
- `sum_layerNorm`: LayerNorm's outputs sum to zero.
- `layerNorm_add_const`: Adding the same number to every input does not change LayerNorm.
- `rmsNorm_mul_left`: With `ε = 0`, scaling the input by `a > 0` does not change RMSNorm.
- `layerNorm_mul_left`: The same for LayerNorm.
- `sum_sq_rmsNorm_le`: For `ε ≥ 0`, the squares of RMSNorm's outputs sum to at most `n`.
- `abs_rmsNorm_le`: So each output of RMSNorm is at most `√n` in size.
- `card_mul_sq_le_of_sum_eq_zero`: For numbers that sum to zero, each square is at most `(n − 1)/n` of the sum of the squares.
- `abs_layerNorm_le`: So each output of LayerNorm is at most `√(n − 1)` in size (`ε ≥ 0`).
- `le_inv_sqrt_of_sq_mul_le`: The scale `1/√a` from below with no square root: `0 ≤ q` and `q²·a ≤ 1` give `q ≤ 1/√a`.
- `inv_sqrt_le_of_le_sq_mul`: And from above: `0 ≤ q` and `1 ≤ q²·a` give `1/√a ≤ q`.
- `abs_div_sqrt_sub_le`: The size of the output, `t/√(t²/n + ε)`, moves by at most `1/√ε` times the size of the input (`ε > 0`).
- `sum_sq_rmsNorm_sub_le`: RMSNorm moves by at most `1/√ε` times its input, in Euclidean distance: `Σ (RMSNorm(x)_i − RMSNorm(y)_i)² ≤ Σ (x_i − y_i)²/ε`.
- `sum_sq_center_sub_le`: Centring does not increase distances.
- `sum_sq_layerNorm_sub_le`: So LayerNorm moves by at most `1/√ε` times its input too.

## 31. Rotary position embeddings (RoPE)

`MechLib/Rotary.lean`, 10 statements. A query or key is a list of pairs of coordinates; RoPE at position `m` turns the `k`-th pair by the angle `m·θ_k`.

- `rot`: Definition of the turn of the plane by an angle.
- `dot2`: Definition of the dot product of two points of the plane.
- `rope`: Definition of RoPE at a position, with frequencies `θ`.
- `pairDot`: Definition of a score: the sum of the dot products of the pairs.
- `dot2_rot_rot`: In the plane: `⟨turn_α u, turn_β v⟩ = ⟨turn_(α−β) u, v⟩`.
- `dot2_rot_self`: A turn keeps lengths.
- `pairDot_rope`: The score depends on the two positions through their difference alone: `⟨RoPE_m q, RoPE_n k⟩ = ⟨RoPE_(m−n) q, k⟩`.
- `pairDot_rope_add`: Moving both positions by the same amount does not change the score.
- `pairDot_rope_self`: RoPE keeps the size of a query or key.
- `pairDot_rope_same`: At equal positions RoPE changes no score.

## 32. Convolutions

`MechLib/Convolution.lean`, 6 statements. A one-dimensional convolution with a filter `w` on finitely many offsets: `(w ⋆ x)_i = Σ_j w_j·x_(i−j)`, for a signal `x` on the integers.

- `conv1`: Definition of the convolution.
- `conv1_shift`: Shifting the input shifts the output by the same amount.
- `conv1_add`: The convolution of a sum is the sum of the convolutions.
- `conv1_smul`: Scaling the input scales the output.
- `abs_conv1_le`: An output is at most the filter's absolute sum times the largest input.
- `sum_sq_conv1_le`: Young's inequality on a window: for an input that is zero outside a finite set, the squares of the outputs on any finite window sum to at most `(Σ_j |w_j|)²` times the input's sum of squares.

## 33. The variance of a Lipschitz function of normal inputs (Poincaré)

`MechLib/Poincare.lean`, 6 statements. Inputs: independent standard normal numbers; `f` is `L`-Lipschitz for the Euclidean distance.

- `lintegral_sq_sum_mul_stdGaussianPi`: The second moment of a linear form: `E[(Σ c_i·y_i)²] = Σ c_i²`.
- `lintegral_sq_fderiv_stdGaussianPi`: So the derivative at `x` applied to a normal `y` has `E[(Df(x)·y)²] = Σ_i (∂_i f(x))²`.
- `lintegral_comp_deriv_path_eq`: Along the path `θ ↦ x sin θ + y cos θ`, at each angle the derivative has the law of `Df(x)·y` for an independent pair, for any function of it.
- `ofReal_sq_sub_le_path`: Jensen along the path for the square: `(f(x) − f(y))² ≤ (π/2)·∫ over [0, π/2] of the squared derivative along the path`.
- `variance_le_pi_sq_div_eight_mul_integral_sum_sq_fderiv`: The Poincaré inequality with constant `π²/8`: `Var f ≤ (π²/8)·E[Σ_i (∂_i f)²]`. (The best constant is 1.)
- `variance_le_of_lipschitz`: So `Var f ≤ π²L²/8`. Sharper by a factor 2 than what the concentration bound of section 29 gives for the variance.

## 34. Random projections (Johnson–Lindenstrauss)

`MechLib/RandomProjection.lean`, 3 statements. `G` is a `k × d` matrix of independent standard normal entries, `x ≠ 0` a vector.

- `stdGaussianMatrix_map_mulVec`: `G` applied to a unit vector gives `k` independent standard normal numbers, so `‖Gx‖²/‖x‖²` has the chi-square law with `k` degrees (section 20).
- `stdGaussianMatrix_real_le_sum_sq_mulVec_le`: The upper tail: `P(‖Gx‖² ≥ (1 + ε)·k·‖x‖²) ≤ (√((1 + ε)·e^(−ε)))^k` for `ε ≥ 0`.
- `stdGaussianMatrix_real_sum_sq_mulVec_le_le`: The lower tail: `P(‖Gx‖² ≤ (1 − ε)·k·‖x‖²) ≤ (√((1 − ε)·e^ε))^k` for `0 ≤ ε < 1`. Both are about `e^(−kε²/4)`; with the union bound over the differences of `n` points, `G/√k` keeps all their distances within `1 ± ε` once `k` is of order `log n/ε²`.

## 35. Kullback–Leibler divergence and Pinsker's inequality

`MechLib/Pinsker.lean`, 9 statements. `p` and `q` are distributions on a finite set (nonnegative, each summing to 1), with `q_i = 0` only where `p_i = 0`. `kl = Σ p_i log(p_i/q_i)`, and `tvDist` is half of `Σ |p_i − q_i|`.

- `kl`, `tvDist`: The two definitions.
- `three_mul_sq_div_le_mul_log_add_one_sub`: The one-variable bound behind it: `x log x + 1 − x ≥ 3(x − 1)²/(2(x + 2))` for `x ≥ 0`.
- `three_mul_sq_div_le_mul_log`: One term: `(3/2)(p − q)²/(p + 2q) ≤ p log(p/q) − p + q`.
- `sq_sum_abs_sub_le_two_mul_kl`: Pinsker: `(Σ |p_i − q_i|)² ≤ 2·kl`.
- `two_mul_tvDist_sq_le_kl`: The same as `2·tvDist² ≤ kl`.
- `kl_nonneg`: Gibbs: `kl ≥ 0`.
- `abs_sum_sub_le_tvDist`: An event's probabilities under `p` and `q` differ by at most `tvDist` (needs only equal totals).
- `abs_sum_sub_le_sqrt_kl`: So they differ by at most `√(kl/2)`.

## 36. Taylor brackets for sine and cosine, and arcsine bounds on all of [-1, 1]

`MechLib/TrigTaylor.lean`, 13 statements. For `0 ≤ x ≤ 1` the power series of `sin` and `cos` alternate with terms that decrease.

- `sinTaylor`, `cosTaylor`: The first `n` terms of each series.
- `sinTaylor_two_mul_le_sin`, `sin_le_sinTaylor_two_mul_add_one`: An even number of terms is below `sin x`, an odd number above.
- `cosTaylor_two_mul_le_cos`, `cos_le_cosTaylor_two_mul_add_one`: The same for `cos x`.
- `sinTaylor_five`, `sinTaylor_six`, `cosTaylor_five`, `cosTaylor_six`: The four used below as polynomials, of degree 9 and 11 for the sine, 8 and 10 for the cosine.
- `ArcsinBound`: A certificate in additions, products and comparisons that `m·π/2 + r ≤ arcsin(d/(√p√q))`, with `m` in `{-1, 0, 1}`: near a cosine of ±1 the angle is counted from ±π/2, so the bound stays within about `10⁻⁸` of the arcsine on all of [-1, 1] (MechLib's earlier `ArcsinCert` fails below −0.943 and is loose near ±1).
- `le_arcsin_of_arcsinBound`, `le_arcsin_corr_of_arcsinBound`: What it certifies, for numbers and for the cosine between two vectors.

## 37. Cones of three dimensions from their rays (close to the real-input networks)

`MechLib/SimplicialCones.lean`, 23 statements. `openCone3 a b c` is the set of combinations of `a, b, c` with positive coefficients; `det3` and `cross3` are the determinant and the cross product.

- `cross3`, `det3`, `openCone3`, `det3_eq`, `det3_rotate`, `det3_swap`, `det3_self_left`, `det3_self_right`, `sum_cross3_mul`: The definitions and the algebra of the triple product.
- `det3_smul_eq`, `det3_smul_eq_dual`: Cramer's rule both ways: a vector from its coordinates in `a, b, c`, and a linear form from its values at them.
- `openCone3_eq`: With `det3 a b c > 0` the cone is three open half-spaces, with normals `b × c`, `c × a`, `a × b`.
- `cross3_ne_zero_of_det3`, `measurableSet_openCone3`: The normals are not zero, and the cone is measurable.
- `nonneg_of_mem_openCone3`, `pos_of_mem_openCone3`: A linear form `≥ 0` at the three rays is `≥ 0` on the cone, and `> 0` unless it is zero. So checks at the rays decide every sign on the cone.
- `disjoint_openCone3`: Two cones are disjoint when one nonzero linear form is `≥ 0` at the rays of the first and `≤ 0` at those of the second.
- `pairwise_disjoint_fan`: The cones of a fan `o, v i, v (i + 1)` are pairwise disjoint when `det3 o (v i) (v j) > 0` for all `i < j`; a convex polygon of directions is such a fan around one corner.
- `stdGaussianPi_real_openCone3`: The probability of such a cone under normal inputs: `1/8` plus the three arcsines of the cosines between its normals, over `4π`.
- `le_stdGaussianPi_real_three_of_arcsinBound`, `le_stdGaussianPi_real_openCone3`, `le_stdGaussianPi_real_openCone3_rat`: The same bounded below from `ArcsinBound` certificates, for three half-spaces and for a cone, the last with `π` replaced by a rational bound.
- `sum_le_stdGaussianPi_real_of_openCone3`: A set's probability is at least the sum over pairwise disjoint cones inside it.

## 38. Independent coordinates: conditioning on some, signs, the maximum

`MechLib/IndependentCoordinates.lean`, 12 statements. Independent coordinates with one law `ν`.

- `pi_setOf_split`: Conditioning on some coordinates: an event that asks something of them and puts every other coordinate in a set that may depend on them has, as its probability, the integral over the first of the product of the others' probabilities.
- `pi_tie_null`: With a law without atoms, two coordinates are equal with probability zero.
- `pi_setOf_pos_iff_mem`, `pi_setOf_card_pos_eq`: When `ν` puts `1/2` on each side of `0`, a given set of coordinates is exactly the positive ones with probability `2⁻ⁿ`, and exactly `k` are positive with probability `C(n, k)/2ⁿ`.
- `mul_lintegral_Iic_measure_Iio_pow`: The maximum two ways: `(m + 1) ∫_{t ≤ b} ν(below t)ᵐ dν(t) = ν(at most b)^(m+1)`.
- `gaussianReal_Iic_zero`, `gaussianReal_Ioi_zero`, `gaussianReal_Iio`, `gaussianReal_Iic`: The standard normal law puts `1/2` on each side of `0`, and `Φ(t)` below `t`.
- `stdGaussianPi_card_pos_eq`, `stdGaussianPi_card_pos_le_one`: The number of positive normal numbers is binomial; at most one of `n` is positive with probability `(n + 1)/2ⁿ`, so the second largest of ten is positive with probability `1 − 11/1024`.
- `mul_lintegral_Iic_normalCdf_pow`: `∫_{−∞}^b φ Φᵐ = Φ(b)^(m+1)/(m + 1)`: the coordinates below a value integrate out in closed form.

## 39. The top values and the ranks of exchangeable numbers (close to the real-input networks)

`MechLib/TopValues.lean`, 17 statements. `IsTopValues x p`: positions `p 0, …, p (k − 1)` hold the `k` largest coordinates in decreasing order. `rankAbove x i`: how many coordinates are above `x i`.

- `IsTopValues`, `isTopValues_comp_perm`, `measurableSet_isTopValues`, `IsTopValues.unique`, `exists_isTopValues`: The definition, relabelling, measurability, at most one such `p`, and one exists when there are no ties.
- `measure_isTopValues`, `stdGaussianPi_isTopValues`: Exchangeable numbers without ties: given positions hold the top `k` in a given order with probability `1/(n (n − 1) … (n − k + 1))`, `1/720` for the top three of ten.
- `measurableSet_strictAnti`, `pi_isTopValues_lintegral`: The law of the top values and the rest: the probability that the top `k` sit at `p` with values in `A` and every other coordinate `q` in `B q` is the integral, over decreasing `y` in `A`, of the product of the probabilities `ν(B q below every y a)`. Given the top values, the other coordinates are independent below the smallest of them.
- `rankAbove`, `rankAbove_comp_perm`, `rankAbove_lt`, `rankAbove_injective`, `exists_rankAbove_eq`: The rank, relabelling, its range, different ranks without ties, and every rank taken.
- `measure_rankAbove_eq`: A given coordinate has a given rank (the median, the second largest) with probability `1/n`.
- `pi_above_eq_lintegral`, `pi_rankAbove_eq_lintegral`: The law of a coordinate and of those above it, and of the coordinate at a given rank: `C(n − 1, r) ∫_A ν(above t)ʳ ν(at most t)^(n−1−r) dν(t)`.

## 40. Integrals bracketed bin by bin

`MechLib/Quadrature.lean`, 7 statements.

- `mul_le_setLIntegral_of_le`, `setLIntegral_le_mul_of_le`: A function between two constants on a set has its integral there between the constants times the set's mass.
- `setLIntegral_Ioc_eq_sum`: The integral over `(q 0, q K]` is the sum over the bins `(q j, q (j + 1)]`.
- `sum_le_setLIntegral_Ioc_of_monotoneOn`, `setLIntegral_Ioc_le_sum_of_monotoneOn`, `sum_le_setLIntegral_Ioc_of_antitoneOn`, `setLIntegral_Ioc_le_sum_of_antitoneOn`: A monotone function's integral lies between the sums of its values at the bins' ends times the bins' masses. With the normal law's bins of mass `1/K`, an integral becomes a sum of `K` terms.

## 41. Cross-entropy: bounds from the logits

`MechLib/CrossEntropy.lean`, 17 statements. `crossEntropy s z y = logSumExp s z − z y`: the loss of logits `z` when `y` is the right class, as classifiers and language models are trained with.

- `crossEntropy`, `crossEntropy_def`, `crossEntropy_eq_neg_log_softmax`, `crossEntropy_nonneg`, `crossEntropy_eq_log_sum`, `crossEntropy_eq_log_one_add`: The definition; it is `−log softmax_y`, at least `0`, and `log(1 + Σ_{j ≠ y} exp(z_j − z_y))`.
- `crossEntropy_le_of_margin`, `crossEntropy_le_mul_exp_of_margin`: With every other logit at least `m` below, the loss is at most `log(1 + (n − 1)e^{−m})`, so at most `(n − 1)e^{−m}`.
- `log_one_add_exp_le_crossEntropy`, `log_two_le_crossEntropy_of_le`, `lt_of_crossEntropy_lt_log_two`: The loss is at least `log(1 + exp(z_j − z_y))` for every other class; a wrong answer costs at least `log 2`; a loss below `log 2` means the right class is on top.
- `measure_le_lintegral_div_log_two`: The probability of a wrong answer is at most the expected loss over `log 2`.
- `abs_logSumExp_sub_le`, `abs_crossEntropy_sub_le`, `kl_softmax_le`: Logits moved by at most `δ` move the log-sum-exp by at most `δ`, the loss by at most `2δ`, and the output distribution by at most `2δ` in Kullback–Leibler divergence.
- `crossEntropy_mul_le`: With the right class on top, scaling the logits up does not raise the loss.
- `sum_crossEntropy_eq_neg_log_prod`: The losses of the tokens of a sequence add up to minus the log of the probability of the sequence.

## 42. Bounds on a cone from its rays (close to the real-input networks)

`MechLib/ConeBounds.lean`, 8 statements. A point of the cone spanned by rays `g i` is `Σ a_i g_i` with every `a_i ≥ 0`; in a network without biases every hidden quantity is positively homogeneous, and bounds linear in the `a_i` (one number per ray) pass through the network.

- `sum_mul_sum_eq_sum_mul`: A linear form at a point of the cone is the same combination of its values at the rays.
- `relu_sum_le`, `relu_le_sum_of_le_sum`: ReLU of a combination with nonnegative coefficients is at most the combination of the ReLUs, so an upper bound passes through ReLU ray by ray.
- `sum_le_relu_of_sum_le`, `sum_mul_le_relu_of_sum_le`: A lower bound passes through ReLU as it is, or scaled by any `t` in `[0, 1]` (`t = 0` gives `0`).
- `sum_mul_le_sum_of_bounds`, `sum_of_bounds_le_sum_mul`: Through a weighted sum, positive weights take the upper bounds and negative weights the lower ones.
- `pos_of_sum_mul_le`: A margin whose lower bound is positive at every ray is positive on the whole cone, even where units switch on and off inside it.

## 43. The expected loss over regions, and from linear margins under normal inputs

`MechLib/MarginLoss.lean`, 6 statements.

- `lintegral_le_sum_mul_of_le_on`: A function at most `c_k` on each set of a finite cover has its expectation at most `Σ c_k P(S_k)`.
- `crossEntropy_le_sum_exp`: The loss is at most `Σ_{j ≠ y} exp(z_j − z_y)`.
- `gaussianPDFReal_le_inv_sqrt`, `setLIntegral_exp_neg_Ici_gaussianReal_le`: The density of `N(0, v)` is at most `1/√(2πv)`, so the expected `e^{−s}` over `s ≥ 0` is at most `1/√(2πv)`.
- `setLIntegral_exp_neg_sum_mul_le`: Under normal inputs, the expected `exp(−w·x)` where `w·x ≥ 0` is at most `1/(|w|√(2π))`.
- `setLIntegral_crossEntropy_le_of_margin_ge_sum_mul`: On a region where every other class's margin is at least a nonnegative linear form `w_j·x`, the expected loss over the region is at most `Σ_j 1/(|w_j|√(2π))`, however far out the region reaches: the loss of a network without biases, trained with cross-entropy, bounded region by region.

## 44. Steps with a chance each, on independent inputs

`MechLib/Sequential.lean`, 4 statements.

- `prefixOf`, `Steps`, `measurableSet_steps`: The first `t` inputs, the event that every step's condition holds (a condition on the inputs read so far and the next one), and its measurability.
- `prod_le_pi_steps`: If after every start where the earlier steps held the next input meets its step's condition with probability at least `p_t`, all steps hold with probability at least `Π p_t`: a step-by-step bound for a recurrent network reading independent inputs.

## 45. Errors through a stack of layers

`MechLib/Layers.lean`, 9 statements. A proof about a deep network often replaces each layer by a simpler stand-in; `stack f m` applies `f 0`, then `f 1`, up to `f (m − 1)`.

- `stack`, `stack_zero`, `stack_succ`: The definition.
- `errorStack`, `errorStack_zero`, `errorStack_succ`, `errorStack_eq_sum`: The error bound: `0` before any layer, `L_k e + ε_k` after layer `k`; in closed form `Σ_k ε_k Π_{k<j<m} L_j`.
- `dist_stack_le`: If each layer stretches distances by at most `L_k` and each stand-in is within `ε_k` of its layer everywhere, the stand-ins' output is within that bound of the network's at every input. With the cross-entropy bounds (section 41), a language model's loss and answers follow from its stand-in's; a recurrent network is such a stack with one layer per input.
- `dist_add_self_le`: A residual layer `a + h(a)` stretches by at most `1 + L` when `h` stretches by at most `L`.

## 46. Sorted values move no more than the values (close to the real-input networks)

`MechLib/SortedValues.lean`, 7 statements. `sorted x k`: the `k`-th smallest coordinate (the median, the largest, the second largest are such values).

- `sorted`, `sorted_monotone`: The definition; sorted values increase.
- `sorted_le_of_le_card`, `le_sorted_of_le_card`, `le_card_le_sorted`, `le_card_sorted_le`: The `k`-th smallest is at most `c` when at least `k + 1` coordinates are, and at least `c` when at least `n − k` coordinates are; and the counts it meets itself.
- `abs_sorted_sub_le`: If every coordinate moves by at most `ε`, every sorted value moves by at most `ε`.

## 47. Errors through a stack of layers, coordinate by coordinate

`MechLib/CoordinateErrors.lean`, 15 statements. Section 45 carries one number through a stack; this keeps one error per coordinate (per hidden unit, per entry of the residual stream), which is much tighter. A layer whose `i`-th output moves by at most `Σ_j M_ij |a_j − b_j|` passes the errors on through the matrix `M`.

- `errorVec`, `errorVec_zero`, `errorVec_succ`: The bound: `0` before any layer, `Σ_j M_ij e_j + ε_i` after a layer whose stand-in is within `ε_i` of it in coordinate `i`.
- `errorVec_nonneg`, `errorVec_mono`: The bound is at least 0, and grows with the stand-ins' errors.
- `abs_stack_sub_le`: The stand-ins' run is within the bound of the network's run in every coordinate, at every input.
- `abs_stack_sub_le_of_along`: The same, with the layers' bounds needed only along the two runs and only for the layers used.
- `abs_sum_mul_sub_sum_mul_le`: A weighted sum moves by at most `Σ_j |w_j| |a_j − b_j|`.
- `abs_relu_affine_sub_le`: A ReLU layer `relu(W a + c)` has `M = |W|`.
- `abs_relu_step_sub_le`: A recurrent step that also reads an input moves by the state's part plus `Σ_p |U_ip| |t_p − t'_p|` for the input's change.
- `abs_rnn_sub_le`, `abs_rnn_scalar_sub_le`: A recurrent ReLU network run from the same start on two input sequences: its states differ in coordinate `i` by at most the bound with `M = |W|` and, at step `k`, the error the input's change makes (one number per step: `|u_i| |x_k − x'_k|`).
- `abs_readout_sub_le`: A read-out `Σ_i v_i a_i` moves by at most `Σ_i |v_i| e_i`.
- `errorStack_nonneg`, `errorVec_le_errorStack`: With row sums at most `L_k` and errors at most `η_k`, every coordinate's bound is at most the single bound of section 45.

## 48. Loss and accuracy on a finite set of examples

`MechLib/DatasetLoss.lean`, 6 statements. A language model is judged on a finite set of examples (a token in its context): its total cross-entropy and how many it gets right.

- `card_filter_mul_le_sum`: Markov on a finite set: at most `(total) / t` of the examples have a value at least `t`.
- `card_mul_log_two_le_sum_crossEntropy`: At most `(total loss) / log 2` examples are wrong (their label not the strict argmax).
- `abs_sum_crossEntropy_sub_le`: Logits moved by at most `e_d` on example `d` move the total loss by at most `2 Σ_d e_d`.
- `sum_le_sum_card_mul_of_cells`: A total bounded cell by cell: at most `Σ_c (examples in cell c) · B_c`.
- `crossEntropy_const`: The uniform prediction has loss `log (number of labels)`.
- `sum_mul_log_le_sum_crossEntropy`: The floor for predictors that see only a feature of the example (the previous token, say): their total loss is at least the counts' conditional entropy `Σ_g Σ_v n(g, v) log(n(g) / n(g, v))`, whatever logits they give each value of the feature (Gibbs' inequality, group by group).

## 49. The radius of a normal vector is independent of every cone (close to the real-input networks)

`MechLib/GaussianRadius.lean`, 14 statements. A cone is a set closed under multiplying by positive numbers. A network with ReLU and no biases is positively homogeneous, so the regions where it acts one way are cones, and its outputs, errors and margins grow with the length of the input. Throughout, `x` is a standard normal vector with `n` coordinates and `‖x‖² = Σ_i x_i²`.

- `measurable_sum_sq`, `sum_sq_smul`: `‖x‖²` is measurable, and `‖c x‖² = c² ‖x‖²`.
- `cone_inter_sum_sq_le_eq_smul`: The part of a cone with `‖x‖² ≤ r²` is `r` times its part with `‖x‖² ≤ 1`.
- `volume_cone_inter_sum_sq_le`: So that part has `(√t)ⁿ` times the volume of the part with `‖x‖² ≤ 1`.
- `volume_sum_sq_le_one_ne_zero`, `volume_sum_sq_le_one_ne_top`: The unit ball has positive, finite volume.
- `volume_mul_setLIntegral_cone`: Under the volume, `‖x‖²` on a cone is spread as on the whole space, in proportion to the cone's share of the unit ball.
- `prod_gaussianPDF_eq`: The normal density on `ℝⁿ` depends on `‖x‖²` alone.
- `setLIntegral_cone_comp_sum_sq`: **The radius is independent of every cone**: the integral of `g(‖x‖²)` over a cone `C` is `P(C)` times its mean, for every `g ≥ 0`.
- `measure_cone_inter_sum_sq_le`: `P(x ∈ C and ‖x‖² ≤ t) = P(C) · P(‖x‖² ≤ t)`.
- `lintegral_sum_sq_stdGaussianPi`: `E[‖x‖²] = n`.
- `setLIntegral_cone_sum_sq`: `E[‖x‖² ; C] = n · P(C)`.
- `setLIntegral_le_of_le_comp_sum_sq`: A quantity at most `g(‖x‖²)` on a cone has mean there at most `P(C) · E[g(‖x‖²)]` (a loss bounded through a margin that grows with `‖x‖`, say).
- `setLIntegral_le_mul_card_mul`: A squared error at most `K ‖x‖²` on a cone costs at most `K · n · P(C)` in the mean.

## 50. How many coordinates satisfy a condition: the binomial law

`MechLib/ThresholdCounts.lean`, 10 statements. For independent coordinates with one law `ν`, and a measurable condition `P` with probability `p = ν{P}`.

- `setOf_forall_iff_mem_eq_pi`, `measurableSet_forall_iff_mem`, `pi_forall_iff_mem_eq`: Exactly the coordinates of a set `T` satisfy `P`: a box, with probability `p^|T| (1 − p)^(n − |T|)`.
- `setOf_card_filter_eq_biUnion`, `measurableSet_card_filter_eq`: Exactly `k` coordinates satisfy `P`: the union of those boxes over the sets `T` of size `k`.
- `pi_card_filter_eq`: **The binomial law**: exactly `k` coordinates satisfy `P` with probability `C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ`.
- `pi_card_filter_le_eq`: At most `k` of them: the sum of those terms up to `k`.
- `pi_card_filter_lt_eq`: How many of `n` independent numbers lie above `t`: `C(n, k) ν(t, ∞)ᵏ ν(−∞, t]ⁿ⁻ᵏ`.
- `gaussianReal_Ioi`: A standard normal number is above `t` with probability `1 − Φ(t)`.
- `stdGaussianPi_card_filter_lt_eq`: How many of `n` standard normal numbers lie above `t`: `C(n, k) (1 − Φ(t))ᵏ Φ(t)ⁿ⁻ᵏ`.

## 51. The law of the sorted values (close to the real-input networks)

`MechLib/SortedLaw.lean`, 3 statements. `sorted x k`, the `k`-th smallest (section 46): the median of `2m + 1` numbers is `sorted x m`, the second largest of `n` is `sorted x (n − 2)`.

- `sorted_le_iff_le_card`: The `k`-th smallest is at most `t` exactly when at least `k + 1` coordinates are.
- `pi_sorted_le_eq`: For independent coordinates: `P(sorted x k ≤ t) = Σ_{j = k+1}^{n} C(n, j) ν(−∞, t]ʲ ν(t, ∞)ⁿ⁻ʲ`.
- `stdGaussianPi_real_sorted_le_eq`: For standard normal numbers, as a real number: `Σ_{j = k+1}^{n} C(n, j) Φ(t)ʲ (1 − Φ(t))ⁿ⁻ʲ` (the median's distribution function, say).

## 52. Ranks and top values in given intervals, bracketed by products (close to the real-input networks)

`MechLib/RankIntervals.lean`, 7 statements. The laws of section 39 are integrals; when the value in question is only known to lie in an interval `[a, b]` (a bin), they are bracketed by products, rational for bins of equal probability.

- `pi_above_ge`, `pi_above_le`: Coordinate `i` in `A ⊆ [a, b]` with exactly the coordinates of `U` above it: between `ν(b, ∞)^|U| ν(−∞, a]^m ν(A)` and `ν(a, ∞)^|U| ν(−∞, b]^m ν(A)`, `m = n − 1 − |U|`.
- `pi_rankAbove_ge`, `pi_rankAbove_le`: The same for rank `r`, with the factor `C(n − 1, r)`.
- `pi_top_box_eq`: Given coordinates in given sets and every other coordinate in `J`: probability `Π ν(I_a) · ν(J)ⁿ⁻ᵏ`.
- `pi_top_ge`, `pi_top_le`: Given coordinates in given sets and every other coordinate below all of them: at least `Π ν(I_a) · ν(−∞, c)ⁿ⁻ᵏ` with `c` below every set, at most `Π ν(I_a) · ν(−∞, d)ⁿ⁻ᵏ` with `d` above one set.

## 53. Sets of states through a stack of layers

`MechLib/StateSets.lean`, 4 statements. A proof about a recurrent network often follows a set of states through the steps: a box or a zonotope (a centre plus generators times numbers in `[−1, 1]`).

- `stack_mem_of_forall`: If every layer maps its set into the next one, the stack maps the first set into the last.
- `relu_affine_mem_Icc`: A ReLU unit on a box lies between the ReLUs of the smallest and largest values of its input.
- `mul_le_relu_le_add`: The ReLU of `z` in `[l, u]` with `l < 0 < u` lies between `λz` and `λz + μ`, `λ = u / (u − l)`, `μ = −λl`.
- `exists_relu_eq_zonotope`: So it is `λz + μ/2 + eμ/2` for one new number `e` in `[−1, 1]`: the zonotope step of a ReLU layer.

## 54. Second moments on sectors of the plane (close to the real-input networks)

`MechLib/WedgeMoments.lean`, 7 statements. A network with ReLU and no biases on two normal inputs is linear on sectors of the plane (the directions between two rays); on each sector its error is a linear form `w₁x₁ + w₂x₂`, so its mean squared error is a sum of the moments below. Two independent standard normal coordinates throughout.

- `lintegral_sq_gaussianReal`: `E[x²] = 1` for one standard normal coordinate.
- `integral_sq_cos_sin`, `setLIntegral_Ioo_sq_cos_sin`: `∫_a^b (w₁ cos θ + w₂ sin θ)² dθ` in closed form.
- `lintegral_sq_prod_cone`: Over a set given by its angles `I`, the integral of `(w₁x₁ + w₂x₂)²` is `(1/π) ∫_I (w₁ cos θ + w₂ sin θ)² dθ` (`E[r²] = 2`, the angle uniform).
- `lintegral_sq_prod_sector`: Over the sector between the angles `θ₁ ≤ θ₂`: `((w₁² + w₂²)(θ₂ − θ₁)/2 + (w₁² − w₂²)(sin θ₂ cos θ₂ − sin θ₁ cos θ₁)/2 + w₁w₂(sin²θ₂ − sin²θ₁)) / π`.
- `lintegral_sq_prod_wedge`: Over the wedge `0 < x₁`, `0 < cos α x₁ + sin α x₂` (section 25's wedge, probability `(π − α)/(2π)`): `((w₁² + w₂²)(π − α)/2 + (w₁² − w₂²) sin α cos α / 2 + w₁w₂ sin²α) / π`.
- `lintegral_sq_pi_two_sector`: The sector formula for two coordinates given as `x : Fin 2 → ℝ`.

## 55. GPT-2's GELU

`MechLib/GeluTanh.lean`, 19 statements. GPT-2 uses the tanh form of GELU (`gelu_new`): `x/2 · (1 + tanh(√(2/π)(x + 0.044715 x³)))`.

- `geluTanh`, `geluTanh_def`, `geluTanh_eq_mul_sigmoid`: The definition, and its sigmoid form `x σ(2√(2/π)(x + 0.044715 x³))`.
- `two_mul_sqrt_two_div_pi_ge`, `mul_sigmoid_neg_le`: `2√(2/π) ≥ 1.595`, and the bound behind the next ones: `t σ(−2√(2/π)(t + 0.044715 t³)) ≤ 0.175` for `t ≥ 0`.
- `geluTanh_le_relu`, `relu_sub_geluTanh_le`, `abs_geluTanh_sub_relu_le`, `neg_le_geluTanh`: At most ReLU and at least ReLU minus `0.175`; never below `−0.175`.
- `geluTanh_sub_geluTanh_neg`: `g(x) − g(−x) = x`.
- `geluTanh_nonneg_of_nonneg`, `geluTanh_nonpos_of_nonpos`, `le_geluTanh_of_nonpos`, `geluTanh_le_geluTanh_of_nonneg`: Its sign, `x ≤ g(x)` for `x ≤ 0`, and it increases on `[0, ∞)`.
- `geluTanh_mem_of_mem_Icc`: Interval arithmetic: on `[l, u]` it lies between `max(relu l − 0.175, min(l, 0))` and `relu u`.
- `hasDerivAt_sigmoid`, `hasDerivAt_geluTanh`, `abs_deriv_geluTanh_le`: The derivatives; that of GPT-2's GELU lies in `[−0.8355, 1.8355]`.
- `abs_geluTanh_sub_le`: So it is `1.84`-Lipschitz: the step of error bounds through a GPT-2 MLP.

## 56. Floating-point arithmetic: the standard error model

`MechLib/Rounding.lean`, 9 statements. A deployed model runs in floating point, not in real numbers. A rounding `r` with unit roundoff `u` and underflow error `η`: `|r(x) − x| ≤ u|x| + η` (round to nearest: `u = 2⁻²⁴` in float32, `2⁻¹¹` in float16, `2⁻⁸` in bfloat16; overflow is not modelled).

- `IsRounding`: The model.
- `flSumFrom`, `flSum`, `flSumFrom_nil`, `flSumFrom_cons`: A sum accumulated left to right, rounding after each addition.
- `abs_flSumFrom_sub_le`, `abs_flSum_sub_le`: It is within `((1 + u)ⁿ − 1) Σ|xᵢ| + n(1 + u)ⁿ η` of the exact sum (from any start: an error carried in grows by `(1 + u)ⁿ`).
- `abs_flSum_map_sub_le`: A sum of rounded terms (a dot product with rounded products) is within `((1 + u)ⁿ⁺¹ − 1) Σ|pᵢ| + 2n(1 + u)ⁿ η` of the exact sum.
- `one_add_pow_sub_one_le`: Higham's `γₙ`: `(1 + u)ⁿ − 1 ≤ nu / (1 − nu)` when `nu < 1`.

With a margin larger than twice the error (section 9), the floating-point model answers as the real-number one, so a proof about the real-number model carries over to the deployed one.

## 57. Bounded logits, bounded attention scores

`MechLib/BoundedLogits.lean`, 5 statements. After a LayerNorm every coordinate is at most `√(n − 1)` in size (section 30), so with a LayerNorm before every read-out (GPT-2) the logits and attention scores are bounded by the weights alone.

- `abs_sum_mul_affine_layerNorm_le`: A read-out of a LayerNorm with gain `γ` and bias `β`: `|Σᵢ wᵢ(γᵢ LN(x)ᵢ + βᵢ)| ≤ Σᵢ |wᵢ|(|γᵢ|√(n − 1) + |βᵢ|)`.
- `abs_sum_sum_mul_le`: A bilinear form (an attention score) of two bounded vectors: at most `Σᵢ Σⱼ |Mᵢⱼ| Aᵢ Bⱼ`.
- `softmax_ge_of_abs_le`, `softmax_le_of_abs_le`: Scores bounded by `B` give every softmax weight between `e^(−2B)/m` and `e^(2B)/m` over `m` positions.
- `crossEntropy_le_of_abs_le`: Logits bounded by `B` give a loss of at most `2B + log m` over `m` labels.

## 58. LayerNorm and RMSNorm with a floor on the variance

`MechLib/NormalizationFloor.lean`, 4 statements. Section 30 bounds how far a LayerNorm moves through `ε` alone, by `1/√ε` (about 316 for GPT-2's `ε = 10⁻⁵`). In a trained model the residual stream's variance is far from zero, and then the factor is `2/√(μ + ε)` with `μ` a floor for one of the two inputs.

- `mul_sq_sqrt_sub_le`: `n(√(Y²/n + ε) − √(X²/n + ε))² ≤ (Y − X)²`.
- `sq_sqrt_sum_sq_sub_le`: The lengths of `x` and `y` differ by at most the length of `x − y`.
- `sum_sq_rmsNorm_sub_le_of_floor`: If the mean square of `x` is at least `μ`: `Σ(RMSNorm(x) − RMSNorm(y))² ≤ 4 Σ(x − y)² / (μ + ε)`.
- `sum_sq_layerNorm_sub_le_of_floor`: The same for LayerNorm when the variance of `x` is at least `μ`.

## 59. Floating-point errors of exp, tanh, square root and division

`MechLib/RoundingOps.lean`, 12 statements. Section 56 covers sums and dot products; a model also calls `exp` (softmax), `tanh` (GPT-2's GELU), `√` and `/` (LayerNorm, softmax). An implementation `g` of a function `f` has relative error `u` and absolute error `η` when `|g(x) − f(x)| ≤ u|f(x)| + η` for every `x`. A correctly rounded operation has the unit roundoff; a library `exp` or `tanh` a few units in the last place.

- `IsApprox`: Definition: `g` computes `f` with relative error `u` and absolute error `η`.
- `isApprox_comp`: Rounding the exact value (section 56) is such an implementation.
- `abs_exp_sub_one_le`: `|e^d − 1| ≤ e^|d| − 1`.
- `abs_exp_sub_exp_le`: Moving the argument of `exp` from `a` to `a'` moves the value by at most `e^a (e^|a' − a| − 1)`.
- `abs_approx_exp_sub_le`: An implementation of `exp` at a moved argument is within `e^a ((1 + u) e^|a' − a| − 1) + η` of `e^a`.
- `abs_approx_exp_round_sub_le`: The same when the argument is `a` rounded.
- `abs_tanh_sub_tanh_le`: `tanh` moves by at most as much as its argument.
- `abs_approx_tanh_sub_le`: An implementation of `tanh` at a moved argument is within `u + η + |a' − a|` of `tanh a`.
- `abs_div_sub_div_le`: A quotient with moved numerator and denominator, both denominators positive: `|x'/y' − x/y| ≤ (|x' − x| + |x/y| |y' − y|) / y'`.
- `abs_sqrt_sub_sqrt_le`: `|√a' − √a| ≤ |a' − a| / √a` for `a > 0`.
- `abs_round_div_sub_le`: Softmax in floating point. Numerators within `ε` of the exact `e^(zᵢ − m)`, their sum within `ε_S < 1` of the exact sum (at least 1 when `m` is the largest score), and a rounded division: every weight is within `(1 + u)(ε + ε_S)/(1 − ε_S) + u + η` of the exact one.
- `abs_half_mul_one_add_sub_geluTanh_le`: GELU in floating point. With `tanh` of the inner argument computed within `δ`, `x/2 · (1 + t')` is within `|x| δ / 2` of GPT-2's GELU.
