"""A_n generator (KLP 2002), shared by exp. 009 scripts."""

def A(n):
    a = 0
    x = {i: i for i in range(1, n + 1)}
    y = {i: n + i - 1 for i in range(2, n)}
    E = [(a, x[i]) for i in range(1, n + 1)]
    E += [(x[1], y[2])] + [(x[i], y[i]) for i in range(2, n)] + [(x[n], y[n - 1])]
    E += [(y[i], y[i + 1]) for i in range(2, n - 1)]
    return 2 * n - 1, sorted(tuple(sorted(e)) for e in E)

