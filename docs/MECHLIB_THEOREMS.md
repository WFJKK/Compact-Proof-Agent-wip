# MechLib in plain words

All 167 statements of MechLib, the project's library of general theorems, each said simply. The exact Lean statements are in [`MechLib/INDEX.md`](https://github.com/WFJKK/Compact-Proof-Checker/blob/cc4753f6a527c7e9980a6210fc4350e8a2da6e4a/MechLib/INDEX.md) of the Lean project.

A run offers the agent all of it (`open_lane.libraries: [mathlib, mechlib-plus]`) or all but sections 14 to 16 (`[mathlib, mechlib]`), which it then cannot search, read or import.

How to read this:

- Every statement is about numbers, sums, functions or matrices. None is about a particular network.
- Every statement is proved in Lean. The agent may use it without proving it again.
- A line that starts with "Definition" introduces a function. Every other line is a fact.
- The first 13 sections are building blocks: facts about one component. The last 3 are the shortcuts of Gross et al. (2024): statements that checking fewer cases is enough.
- Ten of the building blocks are standard facts that the paper also states: four in section 5 (an average lies between its smallest and largest value) and six in section 10 (the √2 bound, the product bound, the two sums of squared entries).

| Section | File | Statements |
| --- | --- | ---: |
| 1. ReLU | `MechLib/ReLU.lean` | 21 |
| 2. Sigmoid, tanh and SiLU | `MechLib/Activations.lean` | 16 |
| 3. The normal distribution and GELU | `MechLib/Gaussian.lean` | 12 |
| 4. Softmax | `MechLib/Softmax.lean` | 24 |
| 5. Weighted sums and averages | `MechLib/WeightedAverage.lean` | 9 |
| 6. A linear function over a box | `MechLib/Boxes.lean` | 9 |
| 7. A quantity known as a formula plus an error | `MechLib/Affine.lean` | 7 |
| 8. Convex functions on ranges and boxes | `MechLib/Convexity.lean` | 6 |
| 9. Margins: when the winning output stays the winner | `MechLib/Margins.lean` | 6 |
| 10. Sizes of matrix-vector products | `MechLib/Norms.lean` | 19 |
| 11. How well a low-rank map can approximate | `MechLib/LowRank.lean` | 2 |
| 12. Symmetry and counting | `MechLib/Symmetry.lean` | 5 |
| 13. Waves over a whole period | `MechLib/Fourier.lean` | 5 |
| 14. Mean plus difference (a shortcut of Gross et al.) | `MechLib/MeanDiff.lean` | 12 |
| 15. Row spread through a product (a shortcut of Gross et al.) | `MechLib/RowSpread.lean` | 7 |
| 16. Which arrangement is the worst case (a shortcut of Gross et al.) | `MechLib/Rearrange.lean` | 7 |
| Total | 16 files | 167 |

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

`MechLib/Softmax.lean`, 24 statements. Scores `z_1 … z_n` become weights `softmax_i = e^(z_i) / Σ_j e^(z_j)`. `LSE(z) = log Σ_j e^(z_j)` is log-sum-exp.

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

`MechLib/Boxes.lean`, 9 statements. Each `x_i` is only known to lie in a range `[l_i, u_i]` (a box). These give the exact range of `Σ a_i·x_i`.

- `mul_le_max_mul_add_min_mul`: One term, from above: `a·x ≤ max(a,0)·u + min(a,0)·l`. In words: use the upper end if `a` is positive, the lower end if negative.
- `max_mul_add_min_mul_le_mul`: One term, from below: `max(a,0)·l + min(a,0)·u ≤ a·x`.
- `sum_mul_le_of_mem_box`: The whole sum, from above: `Σ a_i·x_i ≤ Σ (max(a_i,0)·u_i + min(a_i,0)·l_i)`.
- `le_sum_mul_of_mem_box`: The whole sum, from below.
- `sum_mul_upperCorner`: That upper bound is reached at a corner of the box (take `u_i` where `a_i ≥ 0`, else `l_i`), so it cannot be improved.
- `sum_mul_lowerCorner`: The lower bound is reached at the opposite corner.
- `abs_sum_mul_sub_le`: The same in centre-and-radius form: if `|x_i − c_i| ≤ r_i` then `|Σ a_i·x_i − Σ a_i·c_i| ≤ Σ |a_i|·r_i`.
- `max_mul_add_min_mul_eq`: The two forms agree: `max(a,0)·u + min(a,0)·l = a·(l+u)/2 + |a|·(u−l)/2`.
- `le_of_monotone_of_mem_box`: For a function that increases in every coordinate: `l ≤ x ≤ u` gives `f(l) ≤ f(x) ≤ f(u)`.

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

`MechLib/Norms.lean`, 19 statements. `‖x‖² = Σ x_j²`. These bound `‖Ax‖` using only sums of entries of `A`, which a checker can compute exactly, with no eigenvalues.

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

## 11. How well a low-rank map can approximate

`MechLib/LowRank.lean`, 2 statements. The lower half of the Eckart-Young theorem, stated without singular values.

- `exists_mem_ne_zero_apply_eq_zero`: If a linear map `B` has rank smaller than the dimension of a subspace `U`, it sends some non-zero vector of `U` to 0.
- `exists_le_norm_sub_apply`: If `A` stretches every vector of `U` by at least `σ`, and `B` has rank smaller than the dimension of `U`, then some non-zero `x` has `‖(A − B)x‖ ≥ σ·‖x‖`. So no map of that rank is closer to `A` than `σ`.

## 12. Symmetry and counting

`MechLib/Symmetry.lean`, 5 statements. When the order of the inputs does not matter, sorted inputs are enough. And how to count inputs by pieces.

- `forall_of_forall_monotone`: If a property of a tuple does not depend on the order of its entries and holds for every sorted tuple, it holds for every tuple.
- `eq_apply_sorted`: A function that ignores the order of its inputs has the same value on a tuple and on its sorted version.
- `apply_eq_of_invariant`: If `f` is unchanged by a transformation `g`, then `f(g(x)) = f(x)` at each `x`. A named form of the assumption, for citing.
- `card_filter_eq_card_sub`: The number of elements with a property is the total minus the number without it.
- `sum_card_le_card_filter`: If non-overlapping pieces of a set contain only elements with a property, their sizes add up to at most the number of elements with that property. This is how a checker's count is shown to be a lower bound.

## 13. Waves over a whole period

`MechLib/Fourier.lean`, 5 statements. Sums of cosines over `k = 0 … n−1`, for networks that compute with waves (modular arithmetic).

- `sum_cos_period_eq_zero`: A cosine wave sums to zero over whole periods: `Σ_k cos(2π·m·k/n + b) = 0` when `n` does not divide `m`.
- `cos_mul_cos`: `cos x · cos y = (cos(x − y) + cos(x + y))/2`.
- `sin_mul_sin`: `sin x · sin y = (cos(x − y) − cos(x + y))/2`.
- `sin_mul_cos`: `sin x · cos y = (sin(x + y) + sin(x − y))/2`.
- `sum_cos_sq_period`: `Σ_k cos²(2π·m·k/n + b) = n/2` when `n` does not divide `2m`.

## 14. Mean plus difference (a shortcut of Gross et al.)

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

## 15. Row spread through a product (a shortcut of Gross et al.)

`MechLib/RowSpread.lean`, 7 statements. The spread of a row is the largest difference between two of its entries. These bound the spread of a row of a product `A·B` without computing the product.

- `abs_sub_le_of_spread`: If `u_i − u_j ≤ D` for all `i, j` then `|u_i − u_j| ≤ D`.
- `spread_le_two_mul_of_abs_le`: If every entry has `|u_i| ≤ c`, the spread is at most `2c`.
- `sum_mul_sub_le_sum_abs_mul`: The core: if row `k` of `B` has spread at most `D_k`, then for a vector `a`: `(aB)_i − (aB)_j ≤ Σ_k |a_k|·D_k`.
- `sum_mul_sub_le_of_summary`: The same after taking a summary row `H` out of `a` first: the spread is at most the spread of `HB` plus `Σ_k |a_k − H_k|·D_k`. This combines row spread with mean plus difference.
- `spread_mul`: For a whole matrix `A`: if `Σ_k |A_rk|·D_k ≤ E` for every row `r`, every row of `AB` has spread at most `E`.
- `spread_add`: The spread of a sum is at most the sum of the spreads.
- `spread_smul`: Multiplying a row by `c` multiplies its spread by at most `|c|`.

## 16. Which arrangement is the worst case (a shortcut of Gross et al.)

`MechLib/Rearrange.lean`, 7 statements. A weighted average `Σ p_k·v_k` with weights `p` on positions and values `v`. These say which arrangement of the values makes it largest or smallest, so that only extreme arrangements need checking.

- `sum_mul_swap_sub`: Swapping the values at positions `i` and `j` changes the sum by exactly `(p_i − p_j)·(v_j − v_i)`.
- `sum_mul_le_sum_mul_swap`: So moving the larger value to the position with the larger weight does not lower the sum.
- `twoPointAverage_eq`: An average of two values: `(a·v₁ + b·v₂)/(a + b) = v₂ + (v₁ − v₂)·a/(a + b)`.
- `twoPointAverage_le_of_shift`: Giving more weight to the larger of two values, and less to the smaller, does not lower their average.
- `sum_le_sum_of_threshold`: Among all sets of positions of a given size, the set with the largest weights has the largest total weight.
- `sum_ge_sum_of_threshold`: And the set with the smallest weights has the smallest total.
- `twoKindAverage_le_of_threshold`: With two kinds of items, a better and a worse one, the weighted average is largest when the better kind sits on the positions with the largest weights.
