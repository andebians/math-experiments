#!/usr/bin/env python3
"""Evidence check (exp. 009): which classes of non-degenerate 5-term
{2}-unit solutions occur as cycle sums of 5-cycles in realisations of a graph?
All 5-term classes for S={2} come from the complete list (gap lemma, see
check_constructions.py).  Realisations: exponent box |e| <= B (search only)."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from itertools import product

def nondeg(u):          # as in check_constructions.py (that module runs on import)
    k = len(u)
    return all(sum(u[i] for i in I) != 0 for r in range(1, k) for I in combinations(range(k), r))

def solutions(p, k):    # complete for S={p} by the gap lemma; span M_5 = 4 for p = 2
    import math
    span = sum(int(math.floor(math.log(j, p) + 1e-12)) for j in range(1, k))
    vals = [s * Fr(p) ** e for s in (1, -1) for e in range(-span, span + 1)]
    return [(Fr(1),) + r for r in product(vals, repeat=k - 1) if 1 + sum(r) == 0 and nondeg((Fr(1),) + r)]
from realisation_levels import realisations
from level_prover import from_g6
import networkx as nx

def canon(v):
    return min(tuple(sorted(a / b for a in v)) for b in v)

ALL = {canon(u) for u in solutions(2, 5)}
B = int(sys.argv[1])
for g6 in sys.argv[2:]:
    P = from_g6(g6)
    G = nx.Graph(P.edges)
    cyc5 = [c for c in nx.simple_cycles(G, length_bound=5) if len(c) == 5]
    R = realisations(P, [2], B)
    hit = set()
    for x in R:
        for c in cyc5:
            v = [x[c[(i + 1) % 5]] - x[c[i]] for i in range(5)]
            if nondeg(v):
                hit.add(canon(v))
    miss = sorted(ALL - hit)
    print(f"{g6}: {len(R)} realisations (S={{2}}, box {B}); 5-cycles {len(cyc5)}; "
          f"5-term classes hit {len(hit & ALL)}/{len(ALL)}; missing: {[tuple(str(a) for a in m) for m in miss]}", flush=True)
