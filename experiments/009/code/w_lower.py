#!/usr/bin/env python3
"""Lower bound for W = J?AA@r_u?N? (exp. 009): first all-parallelogram
{2,3}-realisations (smallest height first, see level6_lower.py) for which no
derivation with steps <= 5 exists (exact search, code/exact_level.py)."""
import sys, time
from fractions import Fraction as F
from itertools import combinations, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import from_g6
from exact_level import closes
from sunits import is_sunit

units = sorted({s * F(2) ** i * F(3) ** j for s in (1, -1) for i in range(-2, 3) for j in range(-2, 3)},
               key=lambda u: (abs(u.numerator) * u.denominator, u))
pairs = {}
for a in units:
    for b in units:
        if a <= b:
            pairs.setdefault(a + b, []).append((a, b))
e = F(1)
cands = []
for u0, u1, u2 in product(units, repeat=3):
    if u0 > u1:
        continue
    for a, b in pairs.get(u0 + u1 - u2 - e, []):
        terms = [u0, u1, -u2, -e, -a, -b]
        if any(sum(terms[i] for i in H) == 0 for r in range(1, 6) for H in combinations(range(6), r)):
            continue
        x = {8: F(0), 10: e, 0: u0, 5: u0 + e, 1: u1, 6: u1 + e, 2: u2, 7: u2 + e, 9: u0 + u1,
             3: u2 + e + a, 4: u2 + e + b}
        if len(set(x.values())) == 11:
            cands.append((max(abs(t.numerator) * t.denominator for t in terms), terms, x))
cands.sort(key=lambda c: c[0])


def generic(terms):
    """No accidental relation sum C_i v_i = 0 with 0 < support <= 5 and |C_i| <= 4
    among the six frame values (the only identical relation is C = m(1,...,1))."""
    v = terms
    if len({abs(t) for t in v}) < 6:
        return False
    rng = range(-4, 5)
    for C in product(rng, repeat=6):
        if 0 < sum(1 for c in C if c) <= 5 and sum(c * t for c, t in zip(C, v)) == 0:
            return False
    return True


ntry = int(sys.argv[1]) if len(sys.argv) > 1 else 3
picked = []
for h, terms, x in cands:
    if generic(terms):
        picked.append((h, terms, x))
        if len(picked) == ntry:
            break
print(f"W: {len(cands)} all-parallelogram realisations (e = 1, non-degenerate relation, injective) in the box; "
      f"testing the {len(picked)} smallest without accidental small relations", flush=True)
for h, terms, x in picked:
    P = from_g6('J?AA@r_u?N?')
    assert all(is_sunit(x[v] - x[u], [2, 3]) for u, v in P.edges)
    t0 = time.time()
    ok5, n5 = closes(P, x, 5, node_limit=50_000)
    t1 = time.time()
    ok6, n6 = closes(from_g6('J?AA@r_u?N?'), x, 6, node_limit=50_000)
    print(f"W ({len(P.cycles)} simple cycles), relation u0+u1-u2-e-a-b = {[str(t) for t in terms]}: "
          f"k=5 {'closes' if ok5 else 'NO derivation'} ({n5} states, {t1 - t0:.0f}s); k=6 {'closes' if ok6 else 'no derivation'} ({n6} states)", flush=True)
    print("   x =", {v: str(x[v]) for v in sorted(x)}, flush=True)
