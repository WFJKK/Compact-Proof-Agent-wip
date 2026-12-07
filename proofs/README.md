# The proofs

Every proof in the README's tables, as it was submitted to the Lean service and as the service scored it. Each
folder holds:

- `Candidate/`: the Lean modules, with the checker and its soundness theorem;
- `manifest.json`: what was submitted (the checker, the soundness theorem, the plan, the certificate, `"run":
  "compiled"`);
- `receipt.json`: the Lean service's receipt (accepted, scored, the certified count, the bill and the length, the
  axioms, the last-bits test, and the sha256 of every module, which match the files here);
- `offered.json` (the agent's proofs only): the check that the proof uses only what the run showed the agent of the
  Lean library.

All were accepted and scored by Compact-Proof-Checker with cost-v3, knowledge minimal, the checker's run made by
the service: the linear and attention proofs at eab37d3 (policy open-lane-policy-v15), the recurrent ones at 97545f5
(policy open-lane-policy-v20, which adds networks on real inputs). Linear max of 4 is the network `max4-v64-s0`,
attention max of 4 is `attn-max4-v64-s0`, the second-largest of 3 is `rnn-2nd-argmax3-real-k1024-s0` (real inputs:
the accuracy lower bound is a share of the probability, counted in cells), all in `models/`.

| Folder | Proof | Checker | Accuracy lower bound | Length (% of brute force) | R |
| --- | --- | --- | ---: | ---: | ---: |
| [`linear-max4/Tree.D`](linear-max4/Tree.D) | agent, round 3 | `Candidate.Tree.D` | 94.39% | 0.264% | 17.6 |
| [`linear-max4/TreeP.D`](linear-max4/TreeP.D) | agent, round 4 | `Candidate.TreeP.D` | 98.47% | 0.615% | 51.4 |
| [`linear-max4/TreeQ.D`](linear-max4/TreeQ.D) | agent, round 5, locked | `Candidate.TreeQ.D` | 99.41% | 0.820% | 82.4 |
| [`linear-max4/pure-convexity`](linear-max4/pure-convexity) | reference: pure convexity | `Candidate.Ref.D` | 71.55% | 0.0051% | 3.5 |
| [`linear-max4/convexity-bad-tokens-fixed`](linear-max4/convexity-bad-tokens-fixed) | reference: convexity, bad tokens fixed | `Candidate.Ref.D` | 99.80% | 0.190% | 527 |
| [`linear-max4/Ref.D`](linear-max4/Ref.D) | reference: best known proof | `Candidate.Ref.D` | 99.80% | 0.0067% | 14,864 |
| [`attn-max4/Checker.D-window-2`](attn-max4/Checker.D-window-2) | agent, round 3, window 2 everywhere | `Candidate.Checker.D` | 99.99% | 0.00563% | 17,755 |
| [`attn-max4/Checker.D-windows-from-plan`](attn-max4/Checker.D-windows-from-plan) | agent, round 3, windows from the plan | `Candidate.Checker.D` | 99.99% | 0.00474% | 21,098 |
| [`attn-max4/Checker2.D`](attn-max4/Checker2.D) | agent, round 4 | `Candidate.Checker2.D` | 99.99% | 0.00387% | 25,845 |
| [`attn-max4/Checker3.D`](attn-max4/Checker3.D) | agent, round 4 | `Candidate.Checker3.D` | 99.99% | 0.00331% | 30,223 |
| [`attn-max4/Checker4.D`](attn-max4/Checker4.D) | agent, round 4 | `Candidate.Checker4.D` | 99.99% | 0.00313% | 31,905 |
| [`attn-max4/Checker5.D`](attn-max4/Checker5.D) | agent, round 5 | `Candidate.Checker5.D` | 99.99% | 0.00305% | 32,820 |
| [`attn-max4/Checker6.D`](attn-max4/Checker6.D) | agent, round 5 | `Candidate.Checker6.D` | 99.99% | 0.00281% | 35,535 |
| [`attn-max4/Checker7.D`](attn-max4/Checker7.D) | agent, round 5, locked | `Candidate.Checker7.D` | 99.99% | 0.00279% | 35,851 |
| [`attn-max4/gross-cubic`](attn-max4/gross-cubic) | reference: Gross et al.'s cubic proof | `Candidate.Cubic.D` | 97.29% | 0.00255% | 36.9 |
| [`attn-max4/gross-sub-cubic`](attn-max4/gross-sub-cubic) | reference: Gross et al.'s sub-cubic proof | `Candidate.Sub.D` | 78.57% | 0.00052% | 4.67 |
| [`rnn-2nd-argmax3-real/BoxChk.D-plan-64-32`](rnn-2nd-argmax3-real/BoxChk.D-plan-64-32) | agent, round 3, plan down to side 32 | `Candidate.BoxChk.D` | 67.89% | 0.0160% | 3.27 |
| [`rnn-2nd-argmax3-real/BoxChk.D-plan-64-16`](rnn-2nd-argmax3-real/BoxChk.D-plan-64-16) | agent, round 3, plan down to side 16 | `Candidate.BoxChk.D` | 81.44% | 0.114% | 5.84 |
| [`rnn-2nd-argmax3-real/BoxChk.D-plan-64-8`](rnn-2nd-argmax3-real/BoxChk.D-plan-64-8) | agent, round 4, plan down to side 8 | `Candidate.BoxChk.D` | 89.95% | 0.601% | 11.0 |
| [`rnn-2nd-argmax3-real/BoxChk.D-plan-64-8-relu`](rnn-2nd-argmax3-real/BoxChk.D-plan-64-8-relu) | agent, round 4, second ReLU bound | `Candidate.BoxChk.D` | 90.86% | 0.488% | 12.4 |
| [`rnn-2nd-argmax3-real/BoxChk.D-by-level`](rnn-2nd-argmax3-real/BoxChk.D-by-level) | agent, round 5, tests placed by level, locked | `Candidate.BoxChk.D` | 94.14% | 0.750% | 19.8 |

- The agent's proofs are the submissions of the runs `linear-max4-ptl-1`, `attn-max4-ptl-1` and
  `rnn-2nd-argmax3-real-ptl-1`, checked on the run's machine (macOS, seatbelt). Their receipts are the service's reply as the run kept it, which adds
  `receipt_path` (where the service wrote the receipt) and `submission` (its number in the round). The reference
  proofs were written by us, not by the agent, and checked in the cloud (Linux, Landlock); the agent has never
  seen them.
- The two convexity proofs are one checker with two plans. It was built from Ref.D's modules and kept the Lean
  name `Candidate.Ref.D`. The five `BoxChk.D` proofs are also one checker: the first three differ only in the plan,
  the fourth changes one bound, and the fifth reads its plan differently.
- In the recurrent run the checkers ran interpreted, not as machine code (a fault of the service, fixed in cc7e136).
  The count, the bill and the length do not depend on it; the times do.

To check one again, submit its folder from a clone of Compact-Proof-Checker at the commit its receipt names
(`digests.commit`: eab37d3, or 97545f5 for the recurrent proofs):

    python3 scripts/accept.py submit <the folder> --repo <this repo> --work <a work folder> \
        --mode landlock --knowledge minimal

with `--mode seatbelt` on macOS. The service only reads the folder; it writes the new receipt to
`<a work folder>/receipts/`. The new receipt should agree with `receipt.json` in the status, the count, the bill,
the length and the modules' digests. The times differ, and on another machine also the isolation and the digests
of the Lean and acceptcheck binaries. Ref.D was checked again this way on 27 November 2026, on the machine that
first checked it: every field agreed except the times.

## Earlier: the recurrent network on a grid

[`rnn-2nd-argmax3/`](rnn-2nd-argmax3) holds the five scored proofs of an earlier run on the same network
(`rnn-2nd-argmax3-ptl-1`, 30 November 2026), in which each number was one of 1,024 fixed values. They were checked
at db0285d (policy open-lane-policy-v16). The run on real inputs replaced it in the README's tables. The two
kinds of bound are different statements: a share of 1,024³ grid points there, a share of the probability over all
real inputs here.

| Folder | Proof | Checker | Accuracy lower bound | Length (% of brute force) | R |
| --- | --- | --- | ---: | ---: | ---: |
| [`rnn-2nd-argmax3/Cell.D`](rnn-2nd-argmax3/Cell.D) | agent, round 2 | `Candidate.Cell.D` | 0.19% | 0.0556% | 1.02 |
| [`rnn-2nd-argmax3/Box.D-depth-5`](rnn-2nd-argmax3/Box.D-depth-5) | agent, round 3, depth 5 | `Candidate.Box.D` | 60.73% | 0.0205% | 2.65 |
| [`rnn-2nd-argmax3/Box.D-depth-6`](rnn-2nd-argmax3/Box.D-depth-6) | agent, round 4, depth 6 | `Candidate.Box.D` | 76.02% | 0.173% | 4.42 |
| [`rnn-2nd-argmax3/Zone.D2`](rnn-2nd-argmax3/Zone.D2) | agent, round 4 | `Candidate.Zone.D2` | 45.04% | 0.00228% | 1.87 |
| [`rnn-2nd-argmax3/Zone.D3`](rnn-2nd-argmax3/Zone.D3) | agent, round 5, locked | `Candidate.Zone.D3` | 78.43% | 0.160% | 4.96 |
