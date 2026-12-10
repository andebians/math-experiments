#!/usr/bin/env python3
"""S-unit computations for experiment 009 (experiment 009).

Conventions: S finite set of primes, U_S = {+-prod p^e}.  A realisation of a
connected graph G assigns distinct rationals x_v with x_u - x_v in U_S for
every edge; no condition on non-edges.  Normalisation: one fixed edge (a, b)
gets x_a = 0, x_b = 1; then equivalence classes <-> normalised realisations.

Sections:
  1 triangle (u + v = 1)                 S = {2} complete, S = {2,3} complete
  2 four-cycle family 0, 1, 1+t, t        S = {2}
  3 K_{2,3}                               S = {p} complete (gap lemma), {2,3} box
  4 the 7-vertex graph F?o~_              S = {2} complete (gap lemma), {2,3} box
  5 C_5 family and K_4 example (vanishing subsums on one cycle)
"""
from fractions import Fraction as Fr
from itertools import product, permutations
import sys


def is_sunit(q, S):
    if q == 0:
        return False
    q = Fr(q)
    for n in (abs(q.numerator), q.denominator):
        for p in S:
            while n % p == 0:
                n //= p
        if n != 1:
            return False
    return True


def box(S, B):
    """All S-units with |exponent| <= B[p] for every p (B dict or int)."""
    if isinstance(B, int):
        B = {p: B for p in S}
    out = []
    ranges = [range(-B[p], B[p] + 1) for p in S]
    for es in product(*ranges):
        v = Fr(1)
        for p, e in zip(S, es):
            v *= Fr(p) ** e
        out.append(v)
        out.append(-v)
    return out


def gap_M(p, n):
    """Gap lemma: nondegenerate sum of n terms +-p^a, sorted exponents
    a_1 <= ... <= a_n satisfy a_{k+1} - a_k <= floor(log_p k)."""
    tot = 0
    for k in range(1, n):
        e = 0
        while p ** (e + 1) <= k:
            e += 1
        tot += e
    return tot


def check_gap_lemma(p, n, B):
    """Brute-force check of the gap lemma: all nondegenerate solutions of
    sum_{i<=n} eps_i p^{a_i} = 0 with min a = 0, max a <= B have max a <= M."""
    M = gap_M(p, n)
    worst = -1
    count = 0
    for exps in product(range(B + 1), repeat=n - 1):
        a = (0,) + exps
        if list(a[1:]) != sorted(a[1:]):
            continue
        for signs in product((1, -1), repeat=n - 1):
            eps = (1,) + signs
            terms = [e * p ** x for e, x in zip(eps, a)]
            if sum(terms) != 0:
                continue
            nondeg = True
            for mask in range(1, 2 ** n - 1):
                if sum(t for i, t in enumerate(terms) if mask >> i & 1) == 0:
                    nondeg = False
                    break
            if nondeg:
                count += 1
                worst = max(worst, max(a))
    return M, worst, count


def triangle(S, B):
    sols = sorted({u for u in box(S, B) if is_sunit(1 - u, S)})
    return sols


def k23_realisations(S, B):
    """Normalised realisations of K_{2,3} with parts {a1,a2}, {b1,b2,b3},
    x_a1 = 0, x_b1 = 1, all b-values and t = w - 1 in the given box."""
    U = box(S, B)
    Uset = set(U)
    res = []
    for t in U:
        w = 1 + t
        if w == 0:
            continue
        cand = [s for s in U if s not in (0, 1, w) and is_sunit(w - s, S)]
        for b2, b3 in permutations(cand, 2):
            res.append((Fr(0), w, Fr(1), b2, b3))
    return res


def k23_cycle_types(r, S):
    """For a K_{2,3} realisation, classify the three 4-cycles a1-bi-a2-bj."""
    a1, a2, b1, b2, b3 = r
    bs = [b1, b2, b3]
    types = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        # 4-cycle a1 -> bi -> a2 -> bj -> a1, terms:
        terms = [bs[i] - a1, a2 - bs[i], bs[j] - a2, a1 - bs[j]]
        vanish = []
        for mask in range(1, 15):
            if sum(t for k, t in enumerate(terms) if mask >> k & 1) == 0:
                vanish.append(mask)
        types.append("nondeg" if not vanish else "alt" if 5 in vanish else "other")
    return types


# graph F?o~_ : edges (0,4),(1,4),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6)
F7_EDGES = [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6)]


def f7_realisations(S, B):
    """Normalised realisations of F?o~_ : x_6 = 0, x_0 = 1 (edge 0-6).
    Every unknown is an edge difference, so the box is complete once B bounds
    all edge-difference exponents (relative to the normalised edge)."""
    U = box(S, B)
    res = []
    x6, x0 = Fr(0), Fr(1)
    for t in U:  # x4 - x0
        x4 = x0 + t
        if x4 in (x6, x0):
            continue
        c1 = [s for s in U if s not in (x6, x0, x4) and is_sunit(x4 - s, S)]  # x1 = s, edge 6-1 and 4-1
        for u in U:  # x5 - x4
            x5 = x4 + u
            if x5 in (x6, x0, x4):
                continue
            c23 = [s for s in U if s not in (x6, x0, x4, x5) and is_sunit(x5 - s, S)]
            for x1 in c1:
                if x1 == x5:
                    continue
                for x2, x3 in permutations(c23, 2):
                    if x1 in (x2, x3):
                        continue
                    x = [x0, x1, x2, x3, x4, x5, x6]
                    assert len(set(x)) == 7
                    assert all(is_sunit(x[a] - x[b], S) for a, b in F7_EDGES)
                    res.append(tuple(x))
    return res


def main():
    out = sys.stdout
    print("== gap lemma brute-force check (p, n, box B): (M, max exponent found, #nondeg solutions)")
    for p, n, B in ((2, 3, 6), (2, 4, 6), (2, 5, 6), (3, 3, 4), (3, 4, 4), (3, 5, 4), (5, 4, 3), (5, 5, 3)):
        print(f"  p={p} n={n} B={B}:", check_gap_lemma(p, n, B))

    print("\n== 1 triangle: normalised realisations (0, 1, u) <-> u + v = 1")
    for S, B in (([2], 1), ([2], 6), ([2, 3], 1), ([2, 3], 10)):
        sols = triangle(S, B)
        print(f"  S={S} box={B}: {len(sols)} solutions u =", [str(u) for u in sols])

    print("\n== 2 four-cycle family 0, 1, 1+t, t with t = 2^n (S={2})")
    seen = set()
    for n in range(1, 11):
        t = Fr(2) ** n
        x = [Fr(0), Fr(1), 1 + t, t]
        ok = len(set(x)) == 4 and all(is_sunit(x[i] - x[(i + 1) % 4], [2]) for i in range(4))
        seen.add(tuple(x))
        assert ok
    print("  n = 1..10: all are realisations; distinct normalised tuples:", len(seen))

    print("\n== 3 K_{2,3}")
    for p in (2, 3, 5, 7):
        M = gap_M(p, 4)
        r = k23_realisations([p], M)
        r_big = k23_realisations([p], M + 4)
        print(f"  S={{{p}}}: gap bound M={M}; normalised realisations in box M: {len(r)}; in box M+4: {len(r_big)}")
        if r and len(r) <= 40:
            for t in r:
                print("     ", [str(v) for v in t], k23_cycle_types(t, [p]))
    for B in (2, 4, 6):
        r = k23_realisations([2, 3], B)
        print(f"  S={{2,3}} box |e|<={B}: {len(r)} normalised realisations (search only, no completeness proof)")
    r = k23_realisations([2, 3], 6)
    import collections
    ws = collections.Counter(t[1] for t in r)
    print("   values w = x_a2 occurring (box 6), number of distinct w:", len(ws))
    print("   sample:", [str(w) for w in sorted(ws)[:12]])

    print("\n== 4 F?o~_ (7 vertices, 9 edges)")
    M5 = gap_M(2, 5)
    L = (len(F7_EDGES) - 1) * M5
    print(f"  S={{2}}: block-chain bound L = (|E|-1)*M_5 = {L}; searching box L")
    r = f7_realisations([2], L)
    print(f"  S={{2}}: normalised realisations: {len(r)}")
    for t in r[:10]:
        print("     ", [str(v) for v in t])
    if r:
        mx = max(max(abs(Fr(v).numerator), Fr(v).denominator) for t in r for v in t)
        print("     largest numerator/denominator occurring:", mx)
    print("  S={3}: graph contains 5-cycles, 2 not in S => no realisations (parity).")
    r23 = f7_realisations([2, 3], 2)
    print(f"  S={{2,3}} box |e|<=2: {len(r23)} normalised realisations (search only)")

    print("\n== 5 C_5 family (S={2}) and K_4 example (S={2,3})")
    for k in range(1, 6):
        tau = Fr(2) ** k
        x = [Fr(1), Fr(0), tau, 1 + tau, 1 + 2 * tau]
        cyc = all(is_sunit(x[i] - x[(i + 1) % 5], [2]) for i in range(5))
        chord = is_sunit(x[0] - x[3], [2])
        print(f"  tau=2^{k}: x={[str(v) for v in x]} C5 edges S-units: {cyc}; chord v0v3 S-unit: {chord}")
    x = [0, 1, 2, 3]
    allunits = all(is_sunit(x[i] - x[j], [2, 3]) for i in range(4) for j in range(i))
    cyc = [x[1] - x[0], x[3] - x[1], x[2] - x[3], x[0] - x[2]]
    print(f"  K_4 = {{0,1,2,3}}, S={{2,3}}: all 6 differences S-units: {allunits}; "
          f"4-cycle 0-1-3-2-0 differences {cyc} (vanishing subsums 1+(-1), 2+(-2))")


if __name__ == "__main__":
    main()
