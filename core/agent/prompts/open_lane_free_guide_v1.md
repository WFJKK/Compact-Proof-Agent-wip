# The checker's rules

This file is the same in every round of the run. It says what a scored proof is, what its checker may use, what it is charged, how it is submitted and what the service refuses. The Lean sources it names are read with read_file.

## 1. What you submit

A result has two parts, and you write the first.

1. Soundness, which is mathematics. You write a checker `D` and prove that, whatever the weights, the count it returns is a lower bound ({SOUND_WORDS}). The service compiles your modules in a box, replays every constant through the kernel, and accepts the soundness theorem only with the standard axioms (propext, Classical.choice, Quot.sound): no sorry, no native_decide.
2. The run, which is arithmetic. The service runs your compiled checker on the network's weights, with your certificate and plan, and takes the count and the bill from that run. You prove nothing about the run and claim no count: there is no instance theorem.
{TABLE_TEST}
For every network the service generates a protected module:
{PROTECTED_INTERFACE}
Your modules import it (and CompactCheck, Mathlib{LIBRARY_IMPORTS}) for `graph` and `task`, and never mention the weights: what you prove holds for every weight{WEIGHT_CONDITION}.

The specification: {SPEC_FILES}.

## 2. The statement, which must match exactly

`D : Checker` is a function of an interpreter `I : Interp` whose operations are the only way to touch a number of the network. The service builds this statement itself:

{STATEMENT}
{PROOF_HINT}
The run the service then makes is `CostM.billed (D Interp.counting) ⟨weights, cert⟩` on the network's weights and your certificate. If that is `some (N, bill)`, N is the count. If it is `none` (the checker fails), there is no count and the submission is rejected.

The full length is L = E (the weights, charged once) + the bill + the number of certificate numbers (charged 1 each).

A PLAN steers a checker for free. Data you computed offline that says WHERE to look (which {UNITS} go into which group, where a loop stops) goes in a plan: natural numbers in the scored block ("plan": [...]), below 2^32, at most 4 per {UNIT} plus 10,000, and small: a plan says where to look and holds no copy of the weights. Its length in a prefix code (an entry v costs 2 x bitlength(v + 1) - 1 bits: 0 costs 1, 63 costs 13) is at most a quarter of the bits of the network's weights; lean_check with `checker` and the plan shows both numbers. The checker is then `D : List Nat → Checker` and reads the plan as ordinary Lean data, with no charge; turning an entry into a number for arithmetic goes through `I.lit`, charged 1. A plan is not trusted: the soundness theorem must hold for every plan,

{STATEMENT_PLAN}

and the service runs `D` on the plan you submit (lean_check takes the same plan). Data written into D's code counts toward its description size; data in a plan does not.

## 3. Operation prices

The interface a checker is written against, the counting interpreter with its prices and the specification lemmas for proofs are in CompactCheck/CountedOps.lean; the counting interpreter's monad and primitives are in CompactCheck/Counted.lean. Read both before you write a checker: every operation's price is stated there.{MORE_SOURCES}

## 4. What a checker may use

The service checks this mechanically and lists what it refused.
- D's own code may use the interpreter's fields, Lean's structural functions on Nat, Bool, List, Array, Option, Prod, Fin and String, your own definitions built from these, and the protected graph and task.
- Never Interp.counting, CostM or Q (the counting interpreter is the service's to run), the protected weights, the certificate as data, or Classical.
- `I.weightShape` and `I.weightSize` (a tensor's shape and data length) are free structural reads. A tensor is well formed when its size is the product of its shape, and a checker may branch on that concrete comparison. Weight shapes and the certificate's size are concrete and may be branched on: this is how one checker reads the sizes of the network it is run on.
- Write no size of this network as a number in the checker: read every size from the weights' shapes, or from the protected graph and task. A session after the proof rounds counts how your checker's cost grows with the sizes and proves that as a theorem about the checker you submitted.
- There is no branching on a truth value `I.B`. It can only become a count (`I.countB`: 1 if true; `I.nscale k`: a concrete k if true), choose between two numbers (`I.selectV`, charged) or pass through a charged gate (`I.band`, `I.bor`, `I.bnot`).
- A count `I.N` is only ever a sum of such terms and concrete numbers (`I.nadd`, `I.nofNat`, `I.nsucc`, `I.nzero`). No operation takes a count together with a truth value, so a product of two truth values costs a gate.

{KNOWLEDGE}

## 5. Limits

On D, its soundness proof and what they depend on:
- It is all you submit, and it may not reference the protected weights.
- The description size of D and the definitions it uses (every node counted, a numeral 1 per bit, a string 8 per byte) is at most the network's size budget: 8192 + 4E, or half the bits of its weights (each weight's sign and significant bits) where that is more, at most 16,384; and never above 24,576, however large the network. A copy of the weights measures more.
- It must replay in the kernel within 120 s.
- Its count must not go with the last bits of the weights. With the run on the network the service runs D, with the same certificate and plan, on copies of the network in which every weight is moved by about 2^-20 or 2^-16 of itself. On each copy D must certify at least 9/10 of what it certifies on the network. A checker that computes on the weights it is given does; one that compares the weights with numbers of this network held in its code certifies nothing there. So leave room in what you compare: a threshold or a certificate number a little inside what the weights give, not exactly on it. A copy moves a sum of products of weights by up to about 2^-16 of the sizes of its terms; several times that is room enough.
- D is run as compiled code, so it must be its own compiled code: nothing `noncomputable` in D or what it uses, and no `implemented_by`, `extern`, `export`, `csimp` or `initialize` in your modules. A checker that cannot be run has no count.

A proof refused scoring stays verified, with its count, and has no length.

## 6. The run, and what is left to the kernel

- lean_check with `checker` (D's name), and with the certificate and the plan you mean to submit, makes the run before you submit. `run` in its answer is the count, the bill and the length a submission of that checker gets, and `last_bits` what it certifies on the copies. It also says whether D stays in the counted language and its description size against the budget, with its largest definitions. It costs a compile and seconds: use it whenever the checker changes. A preview is provisional: only a receipt is a scored result.
- The run on the network and the eight runs on copies get an hour together, and each must run from start to end: Lean stops compiled code that recurses a few million calls deep (a million runs). A lean_check preview gives the nine runs two minutes; when they do not fit, it shows the run on the network alone, if that one was made.
- The kernel checks your soundness proof and nothing about the run. Keep it so: prove your lemmas for every list of {UNITS} or indices and only then apply them to D's own list. A proof step about the concrete run (a `simp` or `split` on it, a `decide`) makes the kernel evaluate the run while checking the proof, which is slow and can exhaust memory, and which this run has no need of.
- Where the soundness proof does have the kernel compute (a decided fact about the graph, say): for the kernel an Array is a list. Building one entry by entry (`Array.ofFn`, `Array.range`, `Array.map`, `push`) walks the list for every entry: 512 entries cost seconds and a gigabyte. Write the data of a tensor of your own as `((List.range n).map f).toArray`. To have the kernel evaluate the specification's `semOps` or `semGraph`, rewrite with `semOps_eqK` or `semGraph_eqK` first (CompactCheck/SemanticsKernel.lean): the same tensors, built from lists and read through a tree.
{MODEL_NOTES}

## 7. Submission format

A checker with its soundness proof, saved with lean_check as Candidate/MyChecker.lean:

{SUBMIT_EXAMPLE}

`modules` are paths in your workspace; the workspace modules they import are added. `certificate` is [] when D reads none; a planned checker adds "plan": [...] to `scored`. The answer is the receipt: status accepted or rejected with the reason, the axioms, the count the run certified (`certified_count`), the scoring block (status scored or refused, the bill and the length) and `arithmetic` (the fraction, the full length, the finishing cost and the score that follow from them).

A lemma is submitted with kind "auxiliary" and `theorem` (its full name, Candidate.<Module>.<name>). It is accepted with no count and no score, and its module is carried into later rounds, where you import it.

## 8. Worked example

{EXAMPLE_PATH}: {EXAMPLE_WORDS} Read it with read_file.
