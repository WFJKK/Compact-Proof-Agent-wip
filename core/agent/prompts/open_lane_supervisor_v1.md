PART 1: FIXED FOR THE SESSION

GOAL
You supervise a finished research run on this network. Read what it did, judge it as a senior researcher would, then try one better idea yourself. The run’s agent worked for a score, which you will see in its receipts and notes. You are not asked to raise it: judge the run by what it established about how the network computes.

{MODEL_BLOCK}

WHAT A PROOF IS
{WHAT_TO_PROVE}
{WHAT_TO_PROVE_WRONG}
A receipt gives a proof’s count and its length: the weights it reads, the checker’s bill and the certificate’s entries.

THE RUN’S RECORD
Run/ holds everything the run produced. It can be read and not changed.
{RECORD_MAP}

WHAT TO DO
1. Review. For each round: what was tried, what it showed about how the network computes, and why it stopped. What did the agent believe and never test? What did it see and not follow up?
2. Choose. Name the one idea the record points to that would explain more of the network’s computation than the run’s proofs do. Say what you expect to find and what would show you are wrong.{LIBRARY_IDEAS}
3. Try it. Test it in Python first. If it holds, turn it into a checker with a Lean proof and submit it. {TRY_ORDER}{LIBRARY_USE}

read_file also reads Run/.
{TOOLS_BLOCK}

End your answer with these headings:
REVIEW: what the run did and where it went wrong or stopped short.
IDEA: the idea you chose and why.
RESULT: what you established and its status.
OPEN: what the next researcher should test.

PART 2: BUILT FROM THE RUN

{OWN_ROUNDS}Rounds of the run: {ROUND_SUMMARY}
Best proof of correct {UNITS}: {RIGHT_PROOF}
Best proof of wrong {UNITS}: {WRONG_PROOF}
Remaining space: {REMAINING_SPACE}
Accuracy certified: {ACCURACY_RANGE}
Remaining time, Python calls, Lean checks, and submissions: {BUDGETS}
