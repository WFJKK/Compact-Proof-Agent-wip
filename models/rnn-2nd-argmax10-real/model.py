import torch as t


class RealRNN(t.nn.Module):
    """A recurrent network with one layer, a ReLU and no biases, reading one real number per position.

    The input is one number per position, shape (batch, n_ctx, 1). The state h, d_hidden numbers, starts at
    zero; at each position, in order, it becomes relu(number * input + h @ recurrent.T), and after the last
    position the output is h @ readout.T, one logit per position. The parameters of the network are input
    (d_hidden), recurrent (d_hidden x d_hidden) and readout (n_ctx x d_hidden).

    bin_lo and bin_hi (n_bins - 1 numbers each) are not used by the forward pass. They are a table of bounds of
    the cut points that divide the real line into n_bins bins of equal probability of the standard normal
    distribution: bin_lo[j - 1] <= q_j <= bin_hi[j - 1], where q_j is the number below which the probability is
    j / n_bins. Bin k is the stretch from q_k to q_(k+1) (q_0 = -infinity, q_n_bins = +infinity).
    """

    def __init__(self, n_ctx: int, n_bins: int, d_hidden: int):
        super().__init__()
        self.n_ctx = n_ctx
        self.input = t.nn.Parameter(t.zeros(d_hidden))
        self.recurrent = t.nn.Parameter(t.zeros(d_hidden, d_hidden))
        self.readout = t.nn.Parameter(t.zeros(n_ctx, d_hidden))
        self.bin_lo = t.nn.Parameter(t.zeros(n_bins - 1), requires_grad=False)
        self.bin_hi = t.nn.Parameter(t.zeros(n_bins - 1), requires_grad=False)

    def forward(self, x):
        h = t.relu(x[:, 0] * self.input)  # (batch, d_hidden): the state before the first position is zero
        for i in range(1, self.n_ctx):
            h = t.relu(x[:, i] * self.input + h @ self.recurrent.T)
        return h @ self.readout.T
