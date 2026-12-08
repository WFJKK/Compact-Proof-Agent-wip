PART 1: SENT EVERY ROUND

GOAL
Find a mechanistic property of this network’s computation that lets you certify more correct {UNITS}, or certify the same {UNITS} more cheaply. Submit a checker and a Lean proof of its soundness. Aim to beat the best cost of finishing shown for this round.

MODEL AND LABELED INPUTS
Network: {NETWORK_ID}. Sizes: {SIZES}. Lean import: {PROTECTED_MODULE}.
Input space: {INPUT_SPACE}. Output indices: {OUTPUT_SPACE}.
Examples (input, correct label): {LABELED_EXAMPLES}.
Python model in model.py:
{MODEL_SOURCE}
Example tool call that loads the weights, runs the model, and prints inputs, predictions, and ground-truth labels:
{MODEL_QUICKSTART}

WHAT TO PROVE AND OPTIMIZE
{WHAT_TO_PROVE}

L = E + checker bill + number of certificate entries
F = L + γ × c × max(0, K − C)
Score = B / best F, starting with brute force at F = B

T is the {UNIT} count, K the evaluator’s reference count of correct {UNITS}, E the weight count, B the brute-force cost, c the cost of brute force on one {UNIT}, and γ the weight of each correct {UNIT} left uncertified. Lean checks soundness and computes the count and bill. Python reports the fraction, full length, finishing cost, and score. Use receipts for scored results; label estimates and previews as provisional.
Evaluator values: T={T}, K={K} ({REFERENCE_KIND}), E={E}, B={B}, c={C_UNIT} ({C_SOURCE}), γ={GAMMA}.
Exact Lean definitions and Python arithmetic:
{METRIC_DEFINITIONS}

TOOLS AND WORKSPACE
run_python: inspect weights, run the model, and test hypotheses. `weights`, `info` and `np` are in scope, and model.py is beside your code. Pass label_inputs (rows of inputs, or the path of a py/<name>.npy holding them) to get aligned input–label pairs: `label_inputs` and `labels` are then in scope, row for row. Reuse Python code in py/ (`save_as` keeps it, `import name` loads py/name.py).
lean_check: write and compile Candidate/ modules (the full `source`, or `edits` to the saved module). Preview a checker’s count and bill with its certificate and optional plan: name it in `checker`.
submit_candidate: submit a checker and soundness proof for evaluation (`scored`), or submit an auxiliary lemma (kind auxiliary, `theorem`). Its answer is the receipt.
read_file and search_library: read workspace files and locate definitions in the offered Lean sources.{LIBRARY_TOOLS}
research_write and research_list: save and find work in Research/ across rounds.
Each tool’s own description gives its arguments. The tools answer one call at a time, and every answer says what is left of this session’s budgets (`remaining`).
Workspace paths and access methods:
{WORKSPACE_MAP}
Checker rules, operation prices, submission format, and worked example:
{CHECKER_REFERENCES}

Use Python or Lean in whatever order advances the proof.{LIBRARY_USE} Save useful code and evidence as you go: each round is a new session that remembers nothing of the one before, and what reaches it is your final answer, Research/, py/ and your Lean modules. End your answer with these headings:
CLAIM: What you established and its status.
WHY IT HELPS: The mechanism and its effect on coverage and cost. Give C/T, L, and F for a scored proof.
NOTES: Useful files, failed approaches, and the next question worth testing.

PART 2: REBUILT EACH ROUND

ROUND {ROUND} OF {TOTAL_ROUNDS}. Scheduled rounds after this one: {ROUNDS_AFTER_THIS}.
Best scored proof or brute-force baseline: {INCUMBENT}
Recent submission outcomes, including reasons for refusals: {RECENT_RECEIPTS}
Previous notes, research files, and carried Lean modules: {HANDOFF}
Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
