import torch as t


class GridRNN(t.nn.Module):
    """A recurrent network with one layer, a ReLU and no biases, reading one number per position, the number
    a token stands for.

    Tokens arrive one-hot, shape (batch, n_ctx, n_values), and token k stands for the number values[k]: the
    lookup x @ values gives the numbers, shape (batch, n_ctx, 1). The state h, d_hidden numbers, starts at
    zero; at each position, in order, it becomes relu(number * input + h @ recurrent.T), and after the last
    position the output is h @ readout.T, one logit per position. The parameters are values (n_values x 1),
    input (d_hidden), recurrent (d_hidden x d_hidden) and readout (n_ctx x d_hidden).
    """

    def __init__(self, n_ctx: int, n_values: int, d_hidden: int):
        super().__init__()
        self.n_ctx = n_ctx
        self.values = t.nn.Parameter(t.zeros(n_values, 1))
        self.input = t.nn.Parameter(t.zeros(d_hidden))
        self.recurrent = t.nn.Parameter(t.zeros(d_hidden, d_hidden))
        self.readout = t.nn.Parameter(t.zeros(n_ctx, d_hidden))

    def forward(self, x):
        numbers = x @ self.values  # (batch, n_ctx, 1)
        h = t.relu(numbers[:, 0] * self.input)  # (batch, d_hidden): the state before the first position is zero
        for i in range(1, self.n_ctx):
            h = t.relu(numbers[:, i] * self.input + h @ self.recurrent.T)
        return h @ self.readout.T
