# ARC's networks

`2nd_argmax_4_3_s<seed>.npz`, seeds 0 to 4: the five fully trained networks of AlgZoo's second-argmax family at 4
hidden units and 3 numbers, 32 weights each (github.com/alignment-research-center/alg-zoo, commit 4433f50, licence
MIT-0; the state dicts `2nd_argmax_4_3_1073741824_<seed>.pth` of its public folder gs://arc-ml-public/alg/zoo).
They are the files of models/rnn-2nd-argmax3/algzoo, byte for byte (Mech-Interp-Agent-level1's model rnn-b,
`models/rnn-b/zoo/rnn-b-s<seed>.npz` at commit 7cfcc6a, which converted the state dicts without running them):
`input` (4 x 1, `rnn.weight_ih_l0`), `recurrent` (4 x 4, `rnn.weight_hh_l0`) and `readout` (3 x 4,
`linear.weight`), float32 as published. sha256:

| Seed | sha256 |
| --- | --- |
| 0 | eb4a7bd3f58321f62d926d44e9e86b020afc5d1399b0f621d32ab2eae92f60a4 |
| 1 | 6a1ce6b15464c4fdb9dfcf9760359f0cd9c8639d61d6e909dc16d8aee23e7c0c |
| 2 | 3d2abdd4950400d6425ce77fd6cf272e3bd3782ff5ad3e44eb5f06c28d9092c9 |
| 3 | 66ef3181172f122d46fbb72490d1a0a969eac6111288d8c14c47d86ccaaf65e1 |
| 4 | 08f97b75b9284de7fbf4cc995f8a086322e3d9d8872c0e8523fe7336c9fd31c7 |

AlgZoo trains them on the position of the second-largest of three numbers drawn from the standard normal
distribution (`task_2nd_argmax`: `x.argsort(-1)[..., -2]`).

`models/rnn-2nd-argmax10-real/make_zoo.py --folder models/rnn-2nd-argmax3-real` makes each network of this
folder's zoo from one of these: ARC's three weights (`input` flattened to 4 numbers) and the table of bounds of
the cut points of 1,024 bins of equal probability (`core.inputs.normal_cut_table`, which is the Lean service's
scripts/normal_table.py) as `bin_lo` and `bin_hi`. On 16,777,216 real inputs drawn from the standard normal
distribution they are right on 98.45%, 89.29%, 75.12%, 83.67% and 94.51% of inputs, seeds 0 to 4. On the grid of
models/rnn-2nd-argmax3 (the 1,024 medians of the same bins) they are right on 98.45%, 89.28%, 75.12%, 83.65% and
94.48%.
