#!/usr/bin/env python3
"""Referee A -- independent check of the second family (Section 4 of the note).

Written from the definitions in note.tex only.  usage:  fam2.py r q
r = p or p^2 (odd), q a prime dividing r-1.
Everything is computed from the group multiplication (power maps, commutation).
"""
import sys, random, itertools, time
from array import array
from collections import Counter, defaultdict

random.seed(2026)

def make_field(r):
    p = next(d for d in range(2, r + 1) if r % d == 0)
    if r == p:
        add = [[(a + b) % p for b in range(p)] for a in range(p)]
        mul = [[(a * b) % p for b in range(p)] for a in range(p)]
    else:
        assert r == p * p, "only r = p or p^2 implemented"
        ns = next(a for a in range(2, p) if all((x * x - a) % p for x in range(p)))
        # elements a + b s, s^2 = ns, code a + p b
        def A(x, y): return (x % p + y % p) % p + p * ((x // p + y // p) % p)
        def M(x, y):
            a, b, c, d = x % p, x // p, y % p, y // p
            return (a * c + ns * b * d) % p + p * ((a * d + b * c) % p)
        add = [[A(x, y) for y in range(r)] for x in range(r)]
        mul = [[M(x, y) for y in range(r)] for x in range(r)]
    R = range(r)
    # field axioms by brute force
    for a in R:
        assert add[a][0] == a and mul[a][1] == a and mul[a][0] == 0
        assert any(add[a][b] == 0 for b in R)
        if a: assert sum(1 for b in R if mul[a][b] == 1) == 1
        for b in R:
            assert add[a][b] == add[b][a] and mul[a][b] == mul[b][a]
            for c in R:
                assert add[add[a][b]][c] == add[a][add[b][c]]
                assert mul[mul[a][b]][c] == mul[a][mul[b][c]]
                assert mul[a][add[b][c]] == add[mul[a][b]][mul[a][c]]
    return p, add, mul

def canon_functional_graph(f, intern):
    """Exact canonical form (Counter of canonical cyclic sequences of rooted-tree ids).
    Leaves are handled in bulk (as a count at the parent), otherwise AHU with interning."""
    N = len(f)
    indeg = array('i', bytes(4 * N))
    for y in f: indeg[y] += 1
    deg = array('i', indeg)
    leafcnt = defaultdict(int)
    for x in range(N):
        if indeg[x] == 0:
            y = f[x]
            leafcnt[y] += 1
            deg[y] -= 1
    children = defaultdict(list)
    def tid(x):
        key = (leafcnt.pop(x, 0), tuple(sorted(children.pop(x, ()))))
        v = intern.get(key)
        if v is None:
            v = len(intern); intern[key] = v
        return v
    stack = [y for y in list(leafcnt) if deg[y] == 0]
    removed = set()
    while stack:
        x = stack.pop()
        removed.add(x)
        y = f[x]
        children[y].append(tid(x))
        deg[y] -= 1
        if deg[y] == 0: stack.append(y)
    seen = bytearray(N)
    comps = Counter()
    ncyc = 0
    for x in range(N):
        if indeg[x] > 0 and not seen[x] and x not in removed:
            cyc = []
            y = x
            while not seen[y]:
                seen[y] = 1
                cyc.append(tid(y))
                y = f[y]
            assert y == x
            L = len(cyc)
            best = tuple(cyc) if L == 1 else min(tuple(cyc[i:] + cyc[:i]) for i in range(L))
            comps[best] += 1
            ncyc += L
    assert not leafcnt and not children
    return comps

def refine_two_maps(fG, gG, fH, gH):
    nG, nH = len(fG), len(fH)
    n = nG + nH
    f = list(fG) + [nG + y for y in fH]
    g = list(gG) + [nG + y for y in gH]
    pf = defaultdict(list); pg = defaultdict(list)
    for x in range(n):
        pf[f[x]].append(x); pg[g[x]].append(x)
    col = [0] * n
    ncol = 1
    while True:
        intern = {}
        new = [0] * n
        for x in range(n):
            key = (col[x], col[f[x]], col[g[x]],
                   tuple(sorted(col[y] for y in pf.get(x, ()))),
                   tuple(sorted(col[y] for y in pg.get(x, ()))))
            v = intern.get(key)
            if v is None:
                v = len(intern); intern[key] = v
            new[x] = v
        col = new
        if len(intern) == ncol: break
        ncol = len(intern)
    return Counter(col[:nG]), Counter(col[nG:]), ncol

class S:
    def __init__(self, which, r, q, fld):
        self.which = which; self.r = r; self.q = q
        self.p, self.A, self.M = fld
        A, M = self.A, self.M
        R = range(r)
        squares = {M[a][a] for a in R}
        self.delta = next(a for a in R if a and a not in squares)
        def order(a):
            n, x = 1, a
            while x != 1: x = M[x][a]; n += 1
            return n
        self.zeta = next(a for a in R if a and order(a) == q)
        zp = [1]
        for _ in range(q - 1): zp.append(M[zp[-1]][self.zeta])
        self.zp = zp
        self.N = q * r ** 7
        self.E = self.p * q
        self.one = self.enc((0, 0, 0, 0, 0, 0, 0, 0))
    def enc(self, x):
        r = self.r
        return ((((((x[0] * r + x[1]) * r + x[2]) * r + x[3]) * r + x[4]) * r + x[5]) * r + x[6]) * self.q + x[7]
    def dec(self, n):
        r = self.r
        k = n % self.q; n //= self.q
        c = []
        for _ in range(7):
            c.append(n % r); n //= r
        c.reverse()
        return tuple(c) + (k,)
    def mul(self, x, y):
        A, M = self.A, self.M
        v1, v2, w1, w2, w3, z1, z2, k = x
        a1, a2, b1, b2, b3, c1, c2, l = y
        if k:
            Ms = M[self.zp[k]]
            b1 = Ms[b1]; b2 = Ms[b2]; b3 = Ms[b3]; c1 = Ms[c1]; c2 = Ms[c2]
        if self.which == 0:   # beta_0(v,w) = (v1 w1 + v2 w2, v1 w2 + v2 w3)
            e1 = A[M[v1][b1]][M[v2][b2]]; e2 = A[M[v1][b2]][M[v2][b3]]
        else:                 # beta_1(v,w) = (v1 w1 + delta v2 w2, v1 w2 + v2 w1)
            e1 = A[M[v1][b1]][M[self.delta][M[v2][b2]]]; e2 = A[M[v1][b2]][M[v2][b1]]
        return (A[v1][a1], A[v2][a2], A[w1][b1], A[w2][b2], A[w3][b3],
                A[A[z1][c1]][e1], A[A[z2][c2]][e2], (k + l) % self.q)
    def elements(self):
        for g in itertools.product(range(self.r), repeat=7):
            for k in range(self.q):
                yield g + (k,)
    def powers(self):
        """pw[t][x] = x^t for t = 0..E-1, by repeated multiplication; asserts x^E = 1."""
        N, E = self.N, self.E
        pw = [array('i', [self.one]) * N, array('i', range(N))]
        for t in range(2, E): pw.append(array('i', bytes(4 * N)))
        mul, enc = self.mul, self.enc
        idx = 0
        one_t = self.dec(self.one)
        for x in self.elements():
            y = x
            for t in range(2, E):
                y = mul(y, x)
                pw[t][idx] = enc(y)
            assert mul(y, x) == one_t, "x^(pq) != 1"
            idx += 1
        assert idx == N
        self.pw = pw

def main():
    r, q = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    fld = make_field(r)
    p = fld[0]
    assert r % 2 == 1 and (r - 1) % q == 0 and all(q % d for d in range(2, q))
    G0, G1 = S(0, r, q, fld), S(1, r, q, fld)
    N, E = G0.N, G0.E
    big = N > 400000
    print(f"r = {r} (p = {p}), q = {q}: |S| = {N}, claimed exponent {E}; delta = {G0.delta}, zeta = {G0.zeta}")
    # e = 1 mod q, 0 mod p ; e' = 0 mod q, 1 mod p
    e = next(t for t in range(E) if t % q == 1 and t % p == 0)
    e2 = next(t for t in range(E) if t % q == 0 and t % p == 1)
    res = {}
    for X in (G0, G1):
        # group axioms on a sample
        for _ in range(40000):
            a, b, c = (X.dec(random.randrange(N)) for _ in range(3))
            assert X.mul(X.mul(a, b), c) == X.mul(a, X.mul(b, c))
        one = X.dec(X.one)
        for _ in range(2000):
            a = X.dec(random.randrange(N))
            assert X.mul(a, one) == a == X.mul(one, a)
        X.powers()
        pw = X.pw
        # orders
        ordc = Counter()
        one_i = X.one
        ords = bytearray(N)
        divs = [d for d in range(1, E + 1) if E % d == 0]
        for x in range(N):
            for d in divs:
                if d == E or pw[d][x] == one_i:
                    ords[x] = d; break
        ordc = Counter(ords)
        claimed = {1: 1, p: r ** 7 - 1, q: (q - 1) * r ** 5, p * q: (q - 1) * r ** 5 * (r * r - 1)}
        print(f"  S_{X.which}: orders {sorted(ordc.items())}; as claimed: {dict(ordc) == claimed}  [{time.time()-t0:.0f}s]")
        assert dict(ordc) == claimed
        # n(u) for u in P: number of elements y of order q commuting with u.
        # (y,u) <-> x = yu, x^e = y, x^e' = u; so n(u) = #{x : x^e' = u, x^e != 1}
        nu = Counter()
        Ny = defaultdict(list)
        for x in range(N):
            y = pw[e][x]
            if y != one_i:
                u = pw[e2][x]
                nu[u] += 1
                Ny[y].append(u)
        Pels = [x for x in range(N) if ords[x] in (1, p)]
        assert len(Pels) == r ** 7
        nmult = Counter(nu.get(u, 0) for u in Pels)
        claimed_n = Counter({(q - 1) * r ** 3: r * r * (r * r - 1), (q - 1) * r ** 5: 1, 0: r ** 7 - 1 - r * r * (r * r - 1)})
        print(f"  S_{X.which}: multiset n(u) (value: multiplicity) = {sorted(nmult.items())}; as claimed: {nmult == claimed_n}")
        if not big and N <= 5000:
            # literal brute force: count commuting pairs (u, y)
            els = [X.dec(i) for i in range(N)]
            ys = [i for i in range(N) if ords[i] == q]
            nu2 = Counter()
            for u in Pels:
                tu = els[u]
                c = 0
                for y in ys:
                    if X.mul(tu, els[y]) == X.mul(els[y], tu): c += 1
                nu2[u] = c
            ok = all(nu2[u] == nu.get(u, 0) for u in Pels)
            print(f"  S_{X.which}: n(u) recomputed by literal commutation test for all (u,y): agrees: {ok}")
            assert ok
            # centralisers C_P(y) = N(y) by literal test
            for y in random.sample(ys, 20):
                cen = sorted(u for u in Pels if X.mul(els[u], els[y]) == X.mul(els[y], els[u]))
                assert cen == sorted(Ny[y])
        # classes of the relation N(y) = N(y')
        cls = Counter(tuple(sorted(v)) for v in Ny.values())
        sizesN = Counter(len(k) for k in cls)
        csz = Counter(cls.values())
        print(f"  S_{X.which}: #y of order q = {len(Ny)}; |N(y)| distribution {dict(sizesN)}; "
              f"class sizes of 'N(y)=N(y')' (size: number of classes) = {dict(csz)}")
        res[X.which] = (nmult, csz)
        del Ny, cls
    print(f"  multisets n(u) equal for beta_0, beta_1: {res[0][0] == res[1][0]}")
    print(f"  class sizes: beta_0 {dict(res[0][1])} (claimed all {(q-1)*r*r}), beta_1 {dict(res[1][1])} (claimed all {(q-1)*r**3})")
    assert set(res[0][1]) == {(q - 1) * r * r} and set(res[1][1]) == {(q - 1) * r ** 3}
    # functional graphs for all t mod E
    intern = {}
    bad = []
    for t in range(E):
        c0 = canon_functional_graph(G0.pw[t], intern)
        c1 = canon_functional_graph(G1.pw[t], intern)
        if c0 != c1: bad.append(t)
        print(f"    t = {t}: components {sum(c0.values())}/{sum(c1.values())}, distinct types {len(c0)}; isomorphic: {c0 == c1}  [{time.time()-t0:.0f}s]")
    print(f"  Gamma_t(S_0) ~ Gamma_t(S_1) for all t mod {E}: {'YES' if not bad else 'NO: ' + str(bad)}")
    if not big:
        hG, hH, nc = refine_two_maps(G0.pw[e], G0.pw[e2], G1.pw[e], G1.pw[e2])
        print(f"  colour refinement for (x^{e}, x^{e2}): {nc} colours, histograms equal: {hG == hH}"
              f"  => {'no common bijection (proved)' if hG != hH else 'not separated by refinement'}")
    print(f"  done in {time.time()-t0:.0f}s")

if __name__ == '__main__':
    main()
