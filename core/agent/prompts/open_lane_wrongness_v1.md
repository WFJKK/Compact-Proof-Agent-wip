PART 1: SENT EVERY ROUND

REMAINING SPACE
The best proof of correct {UNITS} certifies C = {C} of T = {T}. This round works on the other R = {R}: prove as many of them wrong as you can.
{REST_ACCESS}
Every wrong {UNIT} lies in this rest, because a certified {UNIT} is correct.

GOAL
Find a mechanistic property of this network’s computation that explains where its output is wrong. Submit a checker that counts wrong {UNITS} and a Lean proof of its soundness. Aim to beat the best cost shown for this round.

{MODEL_BLOCK}

WHAT TO PROVE AND OPTIMIZE
{WHAT_TO_PROVE_WRONG} With the run’s proof of correct {UNITS} (C = {C}), this certifies an accuracy between C/T and 1 − W/T.

L_w = E + checker bill + number of certificate entries
F_w = L_w + γ × c × max(0, R − W)
Score = c × R / best F_w, starting with brute force on the rest at F_w = c × R

R = T − C is the number of {UNITS} the proof of correct {UNITS} left open, c the cost of brute force on one {UNIT}, and γ the weight of each {UNIT} still open. Lean checks soundness and computes the count and bill. Use receipts for scored results; label estimates and previews as provisional.
Evaluator values: T={T}, C={C}, R={R}, K_w={K_W} (reference count of wrong {UNITS}), E={E}, c={C_UNIT}, γ={GAMMA}.
Exact Lean definitions and Python arithmetic:
{WRONG_DEFINITIONS}

{TOOLS_BLOCK}
In this session every scored submission is a proof of wrong {UNITS}: the service is asked for the statement above.

{CLOSING_BLOCK}

PART 2: REBUILT EACH ROUND

ROUND {ROUND} OF {TOTAL_ROUNDS} for wrong {UNITS}. Rounds of this kind after this one: {ROUNDS_AFTER_THIS}.
Best scored proof of wrong {UNITS}, or the baseline: {INCUMBENT}
Recent submission outcomes of these rounds, including reasons for refusals: {RECENT_RECEIPTS}
Previous notes, research files, and carried Lean modules: {HANDOFF}
Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
