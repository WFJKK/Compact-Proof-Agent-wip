# ARC's networks

Six networks of AlgZoo's second-argmax family at 16 hidden units and 10 numbers, 432 weights each
(github.com/alignment-research-center/alg-zoo, commit 4433f50, licence MIT-0), as Mech-Interp-Agent-level1 carries
them (commit 7cfcc6a), which converted ARC's state dicts without running them (`withheld/rnn/convert.py` there)
into `input` (16 x 1, `rnn.weight_ih_l0`), `recurrent` (16 x 16, `rnn.weight_hh_l0`) and `readout` (10 x 16,
`linear.weight`), float32 as published.

- `2nd_argmax_16_10_s<seed>.npz`, seeds 0 to 4: AlgZoo's five fully trained networks of this size, the state
  dicts `2nd_argmax_16_10_1073741824_<seed>.pth` of its public folder gs://arc-ml-public/alg/zoo (level-1's model
  rnn-c, `models/rnn-c/zoo/rnn-c-s<seed>.npz`).
- `2nd_argmax_16_10_s5.npz`: not of that series. It is the network of ARC's challenge, published outside the zoo
  folder as `one_layer_16_hidden_94_acc_2nd_argmax.pth` (AlgZoo's `example_2nd_argmax`; level-1's
  `models/rnn-g/zoo/rnn-g-s0.npz`). ARC's post "AlgZoo: uninterpreted models with fewer than 1,500 parameters"
  discusses it as the 432-parameter model, 95.3% accurate on standard normal inputs.

sha256:

| Seed | sha256 |
| --- | --- |
| 0 | 352293974dccb4c90ea406c789532477a963a0deec5cded6f59d78344a8dfc08 |
| 1 | 6f289710fc468390910c452c1fcdfb72f801fd85905f0ff3f5a05eb3188ea31f |
| 2 | bd41ad4fe3a0c949f02dfe924b8f40c497f8e7dd44074d635b0d69b81744cc35 |
| 3 | b8f1ad11977a5b0fc48594977d38839283ba3ff432fdcf6008062b70794ede42 |
| 4 | 441e1c508dfcefbec107ce84cf8ffbde856e736e52f3a6489fda578245b4ac05 |
| 5 | 93ec78ef68b5ca1af97fcea09195e672011d451502db6f18456d6812f4a1bc8c |

AlgZoo trains them on the position of the second-largest of ten numbers drawn from the standard normal
distribution (`task_2nd_argmax`: `x.argsort(-1)[..., -2]`).

`models/rnn-2nd-argmax10-real/make_zoo.py` makes each network of this folder's zoo from one of these: ARC's three
weights (`input` flattened to 16 numbers) and the table of bounds of the cut points of 1,024 bins of equal
probability (`core.inputs.normal_cut_table`, which is the Lean service's scripts/normal_table.py) as `bin_lo` and
`bin_hi`. On 16,777,216 real inputs drawn from the standard normal distribution they are right on 90.99%, 88.01%,
94.84%, 93.21%, 88.95% and 95.31% of inputs, seeds 0 to 5 (ARC: 95.3% for seed 5). These are the files of
models/rnn-2nd-argmax10/algzoo, byte for byte.
