"""Second largest: output the position of the second-largest of the n_ctx tokens."""

import numpy as np

DESCRIPTION = (
    "Each input is a sequence of n_ctx tokens in {0, ..., n_values - 1}, given as one-hot vectors; the correct "
    "output is the position (0 to n_ctx - 1) of the second-largest token. Of two equal tokens, the one at the "
    "earlier position counts as the larger."
)
GROUPING = "by the position of the second-largest token"
ENCODING = "one_hot"
GROUP_LABEL = "position of the second-largest token"
LABEL_SYMMETRIC = False  # reordering the tokens moves the second-largest


def input_space(sizes):
    return [sizes["n_values"]] * sizes["n_ctx"]


def label(tokens, sizes):
    """The second position when the positions are sorted by token, largest first, ties by position."""
    t = np.asarray(tokens)
    return np.argsort(-t, axis=1, kind="stable")[:, 1]


def constant_label(ranges, sizes):
    """The label is the same for every input in the product of ranges when every two positions come in the
    same order for all of them: then it is the lower corner's (secondArgmaxConstant in the Lean checker)."""
    n = len(ranges)
    for q in range(n):
        for p in range(n):
            a_lo, a_hi = ranges[q]
            b_lo, b_hi = ranges[p]
            if q < p:  # q comes first when its token is at least p's
                fixed = b_hi <= a_lo or a_hi < b_lo
            elif p < q:  # q comes first when its token is larger than p's
                fixed = b_hi < a_lo or a_hi <= b_lo
            else:
                fixed = True
            if not fixed:
                return None
    return int(label(np.array([[int(r[0]) for r in ranges]]), sizes)[0])


def group(tokens, sizes):
    return label(tokens, sizes)
