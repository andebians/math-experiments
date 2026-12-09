#!/usr/bin/env python3
"""Second test for pairs of exponents, for the pairs on which colour refinement is inconclusive.
Let the exponent be 2*3^k, e = 1 mod 2, e = 0 mod 3^k, e' = 0 mod 2, e' = 1 mod 3^k.  Then x^e is the 2-part and x^e'
the 3-part of x.  For an involution y put N(y) = {x^e' : x^e = y} (the 3-elements commuting with y).  A bijection f
commuting with the e-th and e'-th powers maps involutions to involutions and satisfies f(N(y)) = N(f(y)).  Hence it
preserves (1) the multiset of the sizes |N(y)|, (2) the multiset of the sizes of the classes of the relation
N(y) = N(y'), (3) the multiset of all |N(y) & N(y')|, y != y', (4) the multiset over y of the sorted lists of
|N(y) & N(y')|, y' != y.  If one of these differs for G and H, no bijection commutes with both power maps.
usage: two_exponents_sets.py powers.txt
"""
import sys
from collections import Counter
from two_exponents import read

def inv(g, n):
    e3 = 1
    exp = g['exp']
    assert exp % 2 == 0
    k3 = exp // 2
    e = next(t for t in range(exp) if t % 2 == 1 and t % k3 == 0)
    e2 = next(t for t in range(exp) if t % 2 == 0 and t % k3 == 1 % k3)
    pe, pe2 = g['pow'][e], g['pow'][e2]
    one = g['pow'][0][0]
    N = {}
    for x in range(n):
        y = pe[x]
        if y != one:
            N.setdefault(y, set()).add(pe2[x])
    ys = sorted(N)
    sizes = Counter(len(N[y]) for y in ys)
    cls = Counter(frozenset(N[y]) for y in ys)
    cls_sizes = Counter(cls.values())
    reps = list(cls)
    inter_rows = []
    allint = Counter()
    for a in reps:
        row = Counter()
        for b in reps:
            if a is not b:
                row[len(a & b)] += cls[b]
        row[len(a)] += cls[a] - 1
        inter_rows.append((tuple(sorted(row.items())), cls[a]))
        for kk, vv in row.items():
            allint[kk] += vv * cls[a]
    rows = Counter()
    for r, mult in inter_rows:
        rows[r] += mult
    return (e, e2), dict(sizes), dict(cls_sizes), dict(allint), rows

def main():
    groups = read(sys.argv[1])
    pairs = [((288, 610), (288, 621)), ((432, 95), (432, 96)), ((486, 165), (486, 166)), ((486, 103), (486, 236)),
             ((486, 105), (486, 177)), ((486, 105), (486, 238)), ((486, 177), (486, 238))]
    for a, b in pairs:
        if groups[a]['exp'] % 4 == 0:
            print(f"{a} / {b}: exponent {groups[a]['exp']} divisible by 4, test not applicable (see two_exponents.py)")
            continue
        ia, ib = inv(groups[a], a[0]), inv(groups[b], b[0])
        names = ["|N(y)|", "class sizes", "pairwise intersections", "intersection profiles"]
        diff = [names[i - 1] for i in range(1, 5) if ia[i] != ib[i]]
        print(f"{a} / {b}: exponents (e, e') = {ia[0]}; differing invariants: {diff if diff else 'none'}")
        print(f"    |N(y)|: {sorted(ia[1].items())} vs {sorted(ib[1].items())}; class sizes: {sorted(ia[2].items())} vs {sorted(ib[2].items())}")

if __name__ == '__main__':
    main()
