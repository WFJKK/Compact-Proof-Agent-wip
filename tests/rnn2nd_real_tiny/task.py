"""Second largest of real numbers: output the position of the second-largest of n_ctx real numbers.

The inputs are real (ENCODING "real", core/inputs.py): n_ctx numbers, each from the standard normal
distribution. The input space is that of cells, one bin per position of n_bins bins of equal probability, and
the functions below take cells as well as real numbers: a cell stands for the medians of its bins, so two
positions in one bin hold equal numbers there.
"""

import numpy as np

DESCRIPTION = (
    "Each input is a sequence of n_ctx real numbers, each drawn independently from the standard normal "
    "distribution, given as a tensor of shape (batch, n_ctx, 1); the correct output is the position (0 to "
    "n_ctx - 1) of the second-largest number."
)
GROUPING = "by the position of the second-largest number"
ENCODING = "real"
GROUP_LABEL = "position of the second-largest number"
LABEL_SYMMETRIC = False  # reordering the numbers moves the second-largest


def input_space(sizes):
    return [sizes["n_bins"]] * sizes["n_ctx"]


def label(x, sizes):
    """The second position when the positions are sorted by number, largest first. x is (batch, n_ctx): real
    numbers, or cells (bins), whose numbers are their bins' medians; of two equal numbers the one at the earlier
    position counts as the larger."""
    return np.argsort(-np.asarray(x), axis=1, kind="stable")[:, 1]


def constant_label(ranges, sizes):
    """The label shared by every real input of a box of cells (per position, the bins lo..hi), or None. It is
    constant exactly when one position's bins all lie above the label's and the label's above every other
    position's: numbers of a higher bin are larger, and two numbers of one bin can come in either order. For one
    cell this is the Lean service's test (secondArgmaxCell)."""
    n = len(ranges)
    for a in range(n):
        for lab in range(n):
            if a == lab or not ranges[a][0] > ranges[lab][1]:
                continue
            if all(p in (a, lab) or ranges[lab][0] > ranges[p][1] for p in range(n)):
                return lab
    return None


def group(tokens, sizes):
    return label(tokens, sizes)
