#!/usr/bin/env python3
"""Lower bounds for the basic 11-vertex graphs with prover level 6
(exp. 009): explicit {2,3}-realisations whose exact level
(code/exact_level.py, all derivations) is 6.  Together with the prover's
upper bound this gives level = 6 exactly.  W is done in code/w_lower.py.

T3  = J???FAW`b{?  hub 10, arms (rectangle, edge): 10-{1,2}-7-0, 10-{3,4}-8-0, 10-{5,6}-9-0
T3' = J??E@_KBv`?  hub 10, arms 10-{0,1}-6-9, 10-{2,3}-7-9, 10-8-{4,5}-9 (claw 9)
W   = J?AA@r_u?N?  all 4-cycles parallelograms <=> units u0,u1,u2,e,a,b with
                   u0 + u1 = u2 + e + a + b; x8 = 0, x10 = e, x0 = u0, x5 = u0+e,
                   x1 = u1, x6 = u1+e, x2 = u2, x7 = u2+e, x9 = u0+u1,
                   x3 = u2+e+a, x4 = u2+e+b."""
import sys
from fractions import Fraction as F
from itertools import combinations, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import from_g6
from exact_level import exact_level
from sunits import is_sunit


def check(g6, x, S=(2, 3)):
    P = from_g6(g6)
    assert len(set(x.values())) == P.n
    assert all(is_sunit(x[v] - x[u], list(S)) for u, v in P.edges)
    lev, detail = exact_level(P, x)
    print(f"{g6}: {len(P.edges)} edges, {len(P.cycles)} simple cycles; exact level of the realisation = {lev}; "
          + ", ".join(f"k={k}: {'closes' if ok else 'no derivation'} ({n} states)" for k, (ok, n) in detail.items()), flush=True)
    print("   x =", {v: str(x[v]) for v in sorted(x)}, flush=True)
    return lev


T3 = {10: F(0), 0: F(-18), 1: F(-36), 2: F(6), 7: F(-30), 3: F(-12), 4: F(-4), 8: F(-16),
      5: F(-9), 6: F(-9, 2), 9: F(-27, 2)}
T3b = {10: F(0), 9: F(-18), 0: F(-36), 1: F(6), 6: F(-30), 2: F(-12), 3: F(-4), 7: F(-16),
       8: F(-9, 2), 4: F(-27, 2), 5: F(-9)}
check('J???FAW`b{?', T3)
check('J??E@_KBv`?', T3b)

# W = J?AA@r_u?N?: see code/w_lower.py
