#!/usr/bin/env python3
"""Family B: bilinear groups S_i = P_i : C_q over a finite field F = F_{p^d}, generalising the
order-4374 pair (F = F_3, q = 2) of the-omega-institute.

P_B = V x W x Z = F^2 x F^3 x F^2 with (v,w,z)(v',w',z') = (v+v', w+w', z+z'+B(v,w')),
tau(v,w,z) = (v, zeta*w, zeta*z) for zeta in F^* of order q,  S_B = P_B : <tau>.
B_0(v,w) = (v1 w1 + v2 w2, v1 w2 + v2 w3),   B_1(v,w) = v * (w1 + w2*iota) in E = F[iota] (quadratic extension).

Exhaustive check for small (p^d, q): Gamma_t(S_0) ~ Gamma_t(S_1) for all t, and the simultaneous obstruction
(sizes of the classes of elements of order q having the same centraliser in P).
Only prime fields are implemented here (d = 1), which requires q | p - 1.
"""
import sys
from collections import Counter
from family_a import Canon

def nonresidue(p):
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise ValueError

def make(p, q, variant):
    zeta = next(z for z in range(2, p) if pow(z, q, p) == 1 and all(pow(z, k, p) != 1 for k in range(1, q))) if q > 2 else p - 1
    if q == 2: zeta = p - 1
    nr = nonresidue(p) if p > 2 else None
    def B(v, w):
        if variant == 0:
            return ((v[0] * w[0] + v[1] * w[1]) % p, (v[0] * w[1] + v[1] * w[2]) % p)
        # (v1 + v2 i)(w1 + w2 i), i^2 = nr
        return ((v[0] * w[0] + nr * v[1] * w[1]) % p, (v[0] * w[1] + v[1] * w[0]) % p)
    zp = [pow(zeta, k, p) for k in range(q)]
    def mul(x, y):
        v, w, z, e = x; v2, w2, z2, e2 = y
        s = zp[e]
        w2 = tuple((s * c) % p for c in w2); z2 = tuple((s * c) % p for c in z2)
        b = B(v, w2)
        return (tuple((a + c) % p for a, c in zip(v, v2)), tuple((a + c) % p for a, c in zip(w, w2)),
                tuple((a + c + d) % p for a, c, d in zip(z, z2, b)), (e + e2) % q)
    return mul, zeta

def encode_all(p, q):
    import itertools
    F = range(p)
    return [(v, w, z, e) for e in range(q) for v in itertools.product(F, repeat=2)
            for w in itertools.product(F, repeat=3) for z in itertools.product(F, repeat=2)]

def main():
    p = int(sys.argv[1]); q = int(sys.argv[2])
    assert (p - 1) % q == 0 and p % 2 == 1
    exp = p * q
    elems = encode_all(p, q)
    idx = {x: n for n, x in enumerate(elems)}
    n = len(elems)
    print(f"F_{p}, q={q}: order {n} = {q}*{p}^7, exponent {exp}")
    canon = Canon()
    forms = {}
    classes = {}
    for var in (0, 1):
        mul, zeta = make(p, q, var)
        ident = ((0, 0), (0, 0, 0), (0, 0), 0)
        # power tables for t = 0..exp-1, as arrays
        cur = [idx[ident]] * n
        tabs = []
        for t in range(exp):
            tabs.append(cur)
            cur = [idx[mul(elems[cur[v]], elems[v])] for v in range(n)]
        assert cur == tabs[0], "x^exp != 1"
        forms[var] = [canon.functional_graph(tabs[t]) for t in range(exp)]
        # obstruction: for each element y of order q, the set N(y) = { x^q : x^p = y }  (= C_P(y), as x = b*y)
        # computed purely from power maps
        ordq = [v for v in range(n) if tabs[q][v] == idx[ident] and v != idx[ident]]
        Nsets = {y: set() for y in ordq}
        # exponents: x = b*y commuting, b^p=1, y^q=1.  x^(e_y) = y with e_y = 1 mod q, 0 mod p; x^(e_b) = b with e_b = 1 mod p, 0 mod q
        ey = next(k for k in range(exp) if k % q == 1 % q and k % p == 0)
        eb = next(k for k in range(exp) if k % p == 1 and k % q == 0)
        ys = set(ordq)
        for v in range(n):
            y = tabs[ey][v]
            if y in ys:
                Nsets[y].add(tabs[eb][v])
        sizes = Counter(len(s) for s in Nsets.values())
        eq = Counter(frozenset(s) for s in Nsets.values())
        classes[var] = (len(ordq), sorted(sizes.items()), sorted(Counter(eq.values()).items()))
        print(f"  variant {var}: elements of order {q}: {len(ordq)};  |N(y)| histogram {sorted(sizes.items())};"
              f"  sizes of classes of equal N(y): {sorted(Counter(eq.values()).items())}")
    same = [forms[0][t] == forms[1][t] for t in range(exp)]
    print(f"  Gamma_t isomorphic for all t mod {exp}: {all(same)}  (failures {[t for t in range(exp) if not same[t]]})")
    print(f"  simultaneous obstruction (class sizes differ): {classes[0][2] != classes[1][2]}")
if __name__ == '__main__':
    main()
