#!/usr/bin/env python3
"""Family A: G_m and H_m of order 32 m^2 (m odd), built from explicit multiplication rules.

Elements are tuples (x1, x2, i, j1, j2, e):
  (x1, x2) in Z_m x Z_m = A,   c^i k1^j1 k2^j2 tau^e in Q (i mod 4, j1, j2, e mod 2).
Q = (<c> x <k1> x <k2>) : <tau> with
  variant 'G':  tau c tau = c k1,  tau k1 tau = k1,  tau k2 tau = k2 c^2
  variant 'H':  tau c tau = c,     tau k1 tau = k1,  tau k2 tau = k2 k1
Action on A: c inverts A; tau fixes the first coordinate and inverts the second; k1, k2 act trivially.
"""
import sys, itertools
from collections import Counter

def make_group(m, variant):
    def tau(k):
        i, j1, j2 = k
        if variant == 'G':
            return ((i + 2 * j2) % 4, (j1 + i) % 2, j2)
        return (i, (j1 + j2) % 2, j2)
    def mulQ(q, r):
        (i, j1, j2, e), (i2, j12, j22, e2) = q, r
        k2 = (i2, j12, j22)
        if e:
            k2 = tau(k2)
        return ((i + k2[0]) % 4, (j1 + k2[1]) % 2, (j2 + k2[2]) % 2, (e + e2) % 2)
    def act(q, a):
        i, j1, j2, e = q
        s1 = -1 if i % 2 else 1
        s2 = -1 if (i + e) % 2 else 1
        return ((s1 * a[0]) % m, (s2 * a[1]) % m)
    def mul(x, y):
        a, q = x[:2], x[2:]
        b, r = y[:2], y[2:]
        b2 = act(q, b)
        return ((a[0] + b2[0]) % m, (a[1] + b2[1]) % m) + mulQ(q, r)
    elems = [(x1, x2, i, j1, j2, e) for x1 in range(m) for x2 in range(m)
             for i in range(4) for j1 in range(2) for j2 in range(2) for e in range(2)]
    return elems, mul

def check_group_axioms(elems, mul, sample=4000):
    import random
    rnd = random.Random(1)
    ident = elems[0]
    assert all(mul(ident, x) == x and mul(x, ident) == x for x in elems)
    for _ in range(sample):
        x, y, z = rnd.choice(elems), rnd.choice(elems), rnd.choice(elems)
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
    # every element has an inverse: left multiplication by x is a bijection for sampled x
    for _ in range(40):
        x = rnd.choice(elems)
        assert len({mul(x, y) for y in elems}) == len(elems)

def power_table(elems, mul, exp):
    idx = {x: n for n, x in enumerate(elems)}
    n = len(elems)
    pw = [[0] * n for _ in range(exp)]       # pw[t][v] = index of v^t
    cur = [idx[elems[0]]] * n                # v^0 = identity
    for t in range(exp):
        pw[t] = cur[:]
        cur = [idx[mul(elems[cur[v]], elems[v])] for v in range(n)]
    assert cur == pw[0], "exponent wrong"
    return pw

class Canon:
    """Exact canonical forms of functional graphs with a shared hash-consing table."""
    def __init__(self):
        self.tab = {}
    def ident(self, key):
        return self.tab.setdefault(key, len(self.tab))
    def functional_graph(self, f):
        n = len(f)
        indeg = [0] * n
        for v in range(n):
            indeg[f[v]] += 1
        kids = [[] for _ in range(n)]
        stack = [v for v in range(n) if indeg[v] == 0]
        removed = [False] * n
        tid = [None] * n
        deg = indeg[:]
        while stack:
            v = stack.pop()
            removed[v] = True
            tid[v] = self.ident(('T',) + tuple(sorted(kids[v])))
            w = f[v]
            kids[w].append(tid[v])
            deg[w] -= 1
            if deg[w] == 0:
                stack.append(w)
        comps = []
        seen = [False] * n
        for v in range(n):
            if not removed[v] and not seen[v]:
                cyc = []
                w = v
                while not seen[w]:
                    seen[w] = True
                    cyc.append(self.ident(('T',) + tuple(sorted(kids[w]))))
                    w = f[w]
                L = len(cyc)
                best = min(tuple(cyc[r:] + cyc[:r]) for r in range(L))
                comps.append(best)
        return tuple(sorted(comps))

def orders(pw):
    exp = len(pw); n = len(pw[0]); e = pw[0][0]
    o = [0] * n
    for v in range(n):
        for t in range(1, exp + 1):
            if pw[t % exp][v] == e:
                o[v] = t
                break
    return o

def refine(pw):
    """Colour refinement of the structure (G, all power maps): an invariant of relation ~2."""
    exp = len(pw); n = len(pw[0])
    col = orders(pw)
    while True:
        sig = []
        roots = [[Counter() for _ in range(n)] for _ in range(exp)]
        for t in range(exp):
            for v in range(n):
                roots[t][pw[t][v]][col[v]] += 1
        for v in range(n):
            sig.append((col[v], tuple(col[pw[t][v]] for t in range(exp)),
                        tuple(tuple(sorted(roots[t][v].items())) for t in range(exp))))
        ids = {}
        new = [ids.setdefault(s, len(ids)) for s in sig]
        if len(set(new)) == len(set(col)):
            return sig
        col = new

def phi_invariant(elems, pw, m):
    """Phi = #{x : ord x = 4d with d>1 odd ... } generalised: pairs (u, a), u of order 4, a != 1 of odd order,
    commuting (counted through x = u a), with r(u^2) maximal and s(a) maximal."""
    exp = len(pw); n = len(pw[0]); o = orders(pw)
    r = Counter(); 
    for v in range(n):
        if o[v] == 4:
            r[pw[2][v]] += 1
    # s(a): number of involutions commuting with a = number of y with y^(2-part killed) ... use y of order 2*ord(a) with y^(m+1 ... )
    # simpler: count x with x = u*a decomposition via powers: u = x^(m*m') , a = x^(4*k)
    inv4 = pow(4, -1, m) if m > 1 else 0          # 4*inv4 = 1 mod m
    em = (4 * inv4) % (4 * m)                     # x^em = odd part a
    e2 = (m * pow(m, -1, 4)) % (4 * m)            # x^e2 = 2-part u
    s = Counter()
    for v in range(n):
        if o[v] % 2 == 0 and (o[v] // 2) % 2 == 1 and o[v] > 2:   # order 2*d, d odd > 1
            s[pw[em][v]] += 1                     # involution times a
    rmax = max(r.values()); smax = max(s.values())
    phi = 0
    for v in range(n):
        if o[v] % 4 == 0 and o[v] > 4:
            u = pw[e2][v]; a = pw[em][v]
            if r[pw[2][u]] == rmax and s[a] == smax:
                phi += 1
    return phi, rmax, smax, sorted(Counter(r.values()).items()), sorted(Counter(s.values()).items())

def main():
    ms = [int(x) for x in sys.argv[1:]] or [3, 5]
    for m in ms:
        exp = 4 * m
        data = {}
        for var in 'GH':
            elems, mul = make_group(m, var)
            check_group_axioms(elems, mul)
            pw = power_table(elems, mul, exp)
            data[var] = (elems, pw)
        canon = Canon()
        same = []
        for t in range(exp):
            cg = canon.functional_graph(data['G'][1][t])
            ch = canon.functional_graph(data['H'][1][t])
            same.append(cg == ch)
        og = sorted(Counter(orders(data['G'][1])).items()); oh = sorted(Counter(orders(data['H'][1])).items())
        pg = phi_invariant(data['G'][0], data['G'][1], m); ph = phi_invariant(data['H'][0], data['H'][1], m)
        print(f"m={m} order={32*m*m} exponent={exp}")
        print(f"  order statistics equal: {og == oh}  {og}")
        print(f"  Gamma_t(G) ~ Gamma_t(H) for all t mod {exp}: {all(same)}  (failures: {[t for t in range(exp) if not same[t]]})")
        print(f"  Phi(G)={pg[0]} Phi(H)={ph[0]}  expected 4m(m-1)={4*m*(m-1)} and 0;  r-max={pg[1]},{ph[1]} (8m^2+4m={8*m*m+4*m})  s-max={pg[2]},{ph[2]} (7+4m={7+4*m})")
        print(f"  r histogram G {pg[3]}  H {ph[3]}")
        if m <= 9:
            rg = Counter(refine(data['G'][1])); rh = Counter(refine(data['H'][1]))
            print(f"  stable colourings of (group, all power maps) equal: {rg == rh}  (#colours {len(rg)} vs {len(rh)})")
if __name__ == '__main__':
    main()
