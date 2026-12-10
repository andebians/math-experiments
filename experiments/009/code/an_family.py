#!/usr/bin/env python3
"""Levels of the basic S-prime graphs A_n of Klavzar-Lipovec-Petkovsek 2002
(exp. 009).  A_n: hub a, x_1..x_n, y_2..y_{n-1}; edges a-x_i,
x_1-y_2, x_i-y_i (2<=i<=n-1), x_n-y_{n-1}, path y_2-...-y_{n-1}.
A_3 = K_{2,3}, A_4 = F_7."""
import sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Prover
from rook import rook_embedding

def A(n):
    a = 0
    x = {i: i for i in range(1, n + 1)}
    y = {i: n + i - 1 for i in range(2, n)}
    E = [(a, x[i]) for i in range(1, n + 1)]
    E += [(x[1], y[2])] + [(x[i], y[i]) for i in range(2, n)] + [(x[n], y[n - 1])]
    E += [(y[i], y[i + 1]) for i in range(2, n - 1)]
    return 2 * n - 1, sorted(tuple(sorted(e)) for e in E)

for n in range(3, int(sys.argv[1]) + 1):
    V, E = A(n)
    t = time.time()
    P = Prover(V, E, node_limit=5_000_000)
    lv = P.level(7)
    print(f"A_{n}: {V} vertices, {len(E)} edges, rigid: {rook_embedding(V, E) is None}, level {lv}, {time.time()-t:.1f}s", flush=True)
