THIS SESSION: THE COST AT EVERY SIZE
The proof rounds are over. The best proof is {LOCKED} Nothing in this session is scored.

Show how the checker’s cost grows with the sizes of the network ({SYMBOLS}; on this network {SIZES}): first count in Python, then prove the count in Lean.
1. Count. List the checker’s steps in order: each table it builds and each loop. For each step give how often it runs and what one run costs, in the sizes. Where a count depends on the plan (how many pieces it makes), name it as a parameter of its own. Save cost(sizes, plan) in {COST_FILE}: `sizes` is info["sizes"], `plan` the plan the proof was accepted with (None without one). It must return this proof’s bill, {BILL}, at this network’s sizes.
2. Prove. One theorem about the locked checker: for every size, all weights of those shapes, every certificate and every plan, if its run succeeds then its bill is at most a constant times the leading term of your count. Submit it as an auxiliary lemma.
3. Compare. Brute force costs {BRUTE_FORMULA}
Give the verdict: a smaller exponent, the same exponent with a smaller constant, or no gain.

LOCKED
{LOCKED_MODULES}
These modules are in your workspace: read them with read_file. They cannot be saved over. Your lemma goes in a module of its own that imports them, and names {CHECKER}.
The certificate and the plan the proof was accepted with are in your Python workspace as py/locked_proof.json, with the count and the bill of its receipt.

End with: STEPS (the table), THEOREM (its name and statement), VERDICT, ASSUMPTIONS.
