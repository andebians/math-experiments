#!/usr/bin/env python3
"""Referee A -- independent check of the first family (Theorem 1 of the note).

Written from the definitions in Section 3 of note.tex only; no code of
code is imported or copied.

usage: fam1.py 3        (B = Z/3)
       fam1.py 3 3      (B = C3 x C3)
       fam1.py 1        (B trivial: boundary case m = 1)
"""
import sys, random, itertools
from math import gcd
from collections import Counter, defaultdict

random.seed(12345)

# ---------------------------------------------------------------- Q_G, Q_H
def make_Q(which):
    """K0 = Z4 x Z2 x Z2 (additive, coordinates (i,j1,j2)), tau an involution of K0,
    Q = K0 x| <tau>, elements (i,j1,j2,e) = c^i k1^j1 k2^j2 tau^e."""
    def tau(k):
        i, j1, j2 = k
        if which == 'G':      # c -> c k1, k1 -> k1, k2 -> k2 c^2
            return ((i + 2 * j2) % 4, (i + j1) % 2, j2)
        else:                 # c -> c, k1 -> k1, k2 -> k2 k1
            return (i, (j1 + j2) % 2, j2)
    K0 = [(i, j1, j2) for i in range(4) for j1 in range(2) for j2 in range(2)]
    addK = lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2)
    # tau is an automorphism of order 2 of K0
    for x in K0:
        assert tau(tau(x)) == x
        for y in K0:
            assert tau(addK(x, y)) == addK(tau(x), tau(y))
    assert sorted(map(tau, K0)) == sorted(K0)
    elems = [(i, j1, j2, e) for i in range(4) for j1 in range(2) for j2 in range(2) for e in range(2)]
    idx = {x: n for n, x in enumerate(elems)}
    def mul(x, y):
        kp = y[:3]
        if x[3]:
            kp = tau(kp)
        k = addK(x[:3], kp)
        return (k[0], k[1], k[2], (x[3] + y[3]) % 2)
    table = [[idx[mul(x, y)] for y in elems] for x in elems]
    return elems, idx, table

def s1(q): return 1 if q[0] % 2 == 0 else -1
def s2(q): return 1 if (q[0] + q[3]) % 2 == 0 else -1

# ---------------------------------------------------------------- B
def make_B(invs):
    els = list(itertools.product(*[range(n) for n in invs])) if invs else [()]
    idx = {x: n for n, x in enumerate(els)}
    m = len(els)
    add = [[idx[tuple((a + b) % n for a, b, n in zip(x, y, invs))] for y in els] for x in els]
    neg = [idx[tuple((-a) % n for a, n in zip(x, invs))] for x in els]
    return els, idx, add, neg, m

# ---------------------------------------------------------------- G_B / H_B
class Grp:
    def __init__(self, which, invs):
        self.which = which
        self.Qel, self.Qidx, self.Qtab = make_Q(which)
        self.Bel, self.Bidx, self.Badd, self.Bneg, self.m = make_B(invs)
        m = self.m
        self.N = 32 * m * m
        self.S1 = [s1(q) for q in self.Qel]
        self.S2 = [s2(q) for q in self.Qel]
        self.e = self.enc(self.Bidx[tuple(0 for _ in invs)], self.Bidx[tuple(0 for _ in invs)], self.Qidx[(0, 0, 0, 0)])
    def enc(self, a1, a2, q): return (a1 * self.m + a2) * 32 + q
    def dec(self, x):
        q = x % 32; x //= 32
        return x // self.m, x % self.m, q
    def mul(self, x, y):
        a1, a2, q = self.dec(x); b1, b2, p = self.dec(y)
        if self.S1[q] < 0: b1 = self.Bneg[b1]
        if self.S2[q] < 0: b2 = self.Bneg[b2]
        return self.enc(self.Badd[a1][b1], self.Badd[a2][b2], self.Qtab[q][p])

def canon_functional_graph(f, intern):
    """Exact canonical form of the functional graph x -> f[x].
    Trees: AHU with interning (dictionary of tuples, no hashing shortcuts);
    cycles: least rotation of the cyclic sequence of tree ids; result: sorted list."""
    n = len(f)
    indeg = [0] * n
    for x in range(n): indeg[f[x]] += 1
    deg = indeg[:]
    stack = [x for x in range(n) if deg[x] == 0]
    removed = [False] * n
    children = defaultdict(list)
    def tid(x):
        key = ('T', tuple(sorted(children.pop(x, ()))))
        v = intern.get(key)
        if v is None:
            v = len(intern); intern[key] = v
        return v
    while stack:
        x = stack.pop()
        removed[x] = True
        y = f[x]
        children[y].append(tid(x))
        deg[y] -= 1
        if deg[y] == 0 and y != x:
            stack.append(y)
    comps = []
    seen = [False] * n
    for x in range(n):
        if not removed[x] and not seen[x]:
            cyc = []
            y = x
            while not seen[y]:
                seen[y] = True
                cyc.append(tid(y))
                y = f[y]
            L = len(cyc)
            comps.append(min(tuple(cyc[i:] + cyc[:i]) for i in range(L)))
    assert all(removed[x] or seen[x] for x in range(n))
    comps.sort()
    return comps

def refine_two_maps(fG, gG, fH, gH):
    """Colour refinement of the structures (G; f, g) and (H; f, g) on their disjoint union.
    Any bijection G -> H commuting with f and with g preserves the colours, so different
    colour histograms prove that no such bijection exists."""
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
    hG = Counter(col[:nG]); hH = Counter(col[nG:])
    return hG, hH, ncol

def main():
    invs = [int(a) for a in sys.argv[1:]]
    invs = [a for a in invs if a > 1]
    G = Grp('G', invs); H = Grp('H', invs)
    m = G.m; N = G.N
    expB = 1
    for a in invs:
        expB = expB * a // gcd(expB, a)
    print(f"B = {invs or 'trivial'}  m = {m}  |G_B| = |H_B| = {N}  exp B = {expB}")

    # ---- Q_G, Q_H: group axioms, Lemma on rho
    for X in (G, H):
        T = X.Qtab
        for a in range(32):
            for b in range(32):
                for c in range(32):
                    assert T[T[a][b]][c] == T[a][T[b][c]]
        e = X.Qidx[(0, 0, 0, 0)]
        assert all(T[e][a] == a == T[a][e] for a in range(32))
        # s1, s2 homomorphisms
        for a in range(32):
            for b in range(32):
                assert X.S1[T[a][b]] == X.S1[a] * X.S1[b] and X.S2[T[a][b]] == X.S2[a] * X.S2[b]
        K = [a for a in range(32) if X.S1[a] == 1 and X.S2[a] == 1]
        assert len(K) == 8 and all(T[a][a] == e for a in K)
        z = {'1': e, 'z0': X.Qidx[(2, 0, 0, 0)], 'z1': X.Qidx[(0, 1, 0, 0)], 'z2': X.Qidx[(2, 1, 0, 0)]}
        zname = {v: k for k, v in z.items()}
        assert all(T[a][a] in zname for a in range(32)), "a square outside Z"
        assert all(T[T[a][a]][T[a][a]] == e for a in range(32))
        rho = {}
        for sg in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            cnt = Counter(zname[T[a][a]] for a in range(32) if (X.S1[a], X.S2[a]) == sg)
            rho[sg] = dict(cnt)
        print(f"  Q_{X.which}: rho by type:", {('%+d%+d' % k): v for k, v in rho.items()})
        inv_by_type = {('%+d%+d' % sg): sum(1 for a in range(32) if (X.S1[a], X.S2[a]) == sg and T[a][a] == e)
                       for sg in ((1, 1), (1, -1), (-1, 1), (-1, -1))}
        print(f"  Q_{X.which}: #(q = q^-1) by type:", inv_by_type)
        X.z = z; X.K = set(K)

    # ---- group axioms of G_B, H_B
    for X in (G, H):
        N = X.N
        for _ in range(30000):
            a, b, c = random.randrange(N), random.randrange(N), random.randrange(N)
            assert X.mul(X.mul(a, b), c) == X.mul(a, X.mul(b, c))
        assert all(X.mul(X.e, a) == a == X.mul(a, X.e) for a in range(N))
        # left multiplication by a few elements is a bijection; every element has an inverse (via powers below)

    # ---- power tables x^t for t = 0 .. E-1 (E = claimed exponent 4 exp B), from the multiplication
    E = 4 * expB
    for X in (G, H):
        N = X.N
        pw = [[X.e] * N, list(range(N))]
        for t in range(2, E + 1):
            prev = pw[-1]
            pw.append([X.mul(prev[x], x) for x in range(N)])
        assert all(v == X.e for v in pw[E]), "x^E != 1 for some x"
        # orders
        ords = [0] * N
        for x in range(N):
            for t in range(1, E + 1):
                if pw[t][x] == X.e:
                    ords[x] = t; break
        X.pw = pw; X.ords = ords
        expo = 1
        for o in set(ords):
            expo = expo * o // gcd(expo, o)
        X.expo = expo
        print(f"  {X.which}_B: exponent = {expo} (claimed {E}); order statistics: {sorted(Counter(ords).items())}")
        assert expo == E
        # check the closed power formula of the note on all elements, t in a range incl. negatives
        def nu(n, s): return n if s == 1 else (n % 2)
        for x in random.sample(range(N), min(N, 3000)):
            a1, a2, q = X.dec(x)
            for t in range(-E, 2 * E):
                # a multiple n*b in B computed by repeated addition
                def times(n, b):
                    n %= expB if expB > 1 else 1
                    r = X.Bidx[tuple(0 for _ in invs)]
                    for _ in range(n): r = X.Badd[r][b]
                    return r
                qt = X.e % 32
                # q^t via table
                qq = X.Qidx[(0, 0, 0, 0)]
                for _ in range(t % 4): qq = X.Qtab[qq][q]
                pred = X.enc(times(nu(t, X.S1[q]), a1), times(nu(t, X.S2[q]), a2), qq)
                assert pred == pw[t % E][x], "power formula fails"
    print("  group axioms (sample), exponent and power formula: OK")
    print("  order multisets equal:", Counter(G.ords) == Counter(H.ords))

    # ---- Theorem 1(a): functional graphs of x -> x^t for all t mod E
    intern = {}
    bad = []
    for t in range(E):
        cG = canon_functional_graph(G.pw[t], intern)
        cH = canon_functional_graph(H.pw[t], intern)
        if cG != cH: bad.append(t)
    print(f"  (a) Gamma_t(G_B) ~ Gamma_t(H_B) for all t mod {E}: {'YES' if not bad else 'NO, fails for t = %s' % bad}")
    # sanity check of the canonical form: it must separate two obviously different maps
    assert canon_functional_graph(G.pw[2], intern) != canon_functional_graph(G.pw[3], intern)

    # ---- Theorem 1(b): invariant argument, numerically
    if m > 1:
        u = next(u for u in range(1, 4 * expB + 1) if u % 4 == 1 and u % expB == 0)
        print(f"  (b) u = {u}")
        data = {}
        for X in (G, H):
            N = X.N
            sq = X.pw[2]; pu = X.pw[u % E]
            r = [0] * N
            for x in range(N): r[sq[x]] += 1
            top = [w for w in range(N) if r[w] == 8 * m * m + 4 * m]
            assert len(top) == 1, f"w0 not unique: {len(top)}"
            w0 = top[0]
            zero = X.Bidx[tuple(0 for _ in invs)]
            assert w0 == X.enc(zero, zero, X.z['z0'])
            S = [w for w in range(N) if pu[w] == w0 and r[w] == 4 * m]
            vals = Counter(r[sq[w]] for w in S)
            # description of S
            desc = Counter(('b1!=0' if X.dec(w)[0] != zero else 'b1=0', 'b2!=0' if X.dec(w)[1] != zero else 'b2=0',
                            [k for k, v in X.z.items() if v == X.dec(w)[2]][0] if X.dec(w)[2] in X.z.values() else '?') for w in S)
            print(f"      {X.which}_B: distribution of r: {sorted(Counter(r).items())}")
            print(f"      {X.which}_B: |S| = {len(S)}, S consists of {dict(desc)}, values r(w^2) for w in S: {dict(vals)}")
            data[X.which] = (len(S), vals)
            X.r = r
        assert data['G'][0] == data['H'][0] == m - 1
        assert data['G'][1] == Counter({8 + 4 * m: m - 1}) and data['H'][1] == Counter({8: m - 1})
        print("      invariant argument of the note confirmed: r(w^2) = 8+4m on S_G and 8 on S_H")
        # independent of the note's argument: colour refinement for the pair of maps (x^2, x^u)
        hG, hH, nc = refine_two_maps(G.pw[2], G.pw[u % E], H.pw[2], H.pw[u % E])
        print(f"      colour refinement for (x^2, x^{u}): {nc} colours; histograms equal: {hG == hH}"
              f"  => {'no common bijection (proved)' if hG != hH else 'refinement does not separate'}")
        # which pairs (t1, t2) are separated by colour refinement?  (information only)
        if N <= 3000:
            sep = []
            for t1 in range(E):
                for t2 in range(t1 + 1, E):
                    hG, hH, nc = refine_two_maps(G.pw[t1], G.pw[t2], H.pw[t1], H.pw[t2])
                    if hG != hH: sep.append((t1, t2))
            print(f"      pairs (t1,t2), 0<=t1<t2<{E}, separated by colour refinement: {sep}")
            # single maps: refinement must never separate (consistency with (a))
            for t in range(E):
                hG, hH, nc = refine_two_maps(G.pw[t], G.pw[t], H.pw[t], H.pw[t])
                assert hG == hH
    else:
        print("  (b) not applicable for m = 1 (2-groups: ~5 implies ~2)")

    # ---- Case 3 of the proof of (a): n_G(w) = n_H(F(w))
    zero = G.Bidx[tuple(0 for _ in invs)]
    okc3 = True
    for t in range(E):
        if t % 4 != 2: continue
        nG = Counter(); nH = Counter()
        for x in range(N):
            if G.dec(x)[2] not in G.K: nG[G.pw[t][x]] += 1
            if H.dec(x)[2] not in H.K: nH[H.pw[t][x]] += 1
        # the same K (as a set of labels) in both groups?
        assert {G.Qel[a] for a in G.K} == {H.Qel[a] for a in H.K}
        for w in range(N):
            a1, a2, q = G.dec(w)
            if q not in G.K:
                assert nG[w] == 0; continue
            qq = q
            if (a1, a2) != (zero, zero):
                if q == G.z['z0']: qq = G.z['z1']
                elif q == G.z['z1']: qq = G.z['z0']
            if nG[w] != nH[H.enc(a1, a2, qq)]: okc3 = False
    print("  Case 3 of the proof of (a): n_G(w) = n_H(F(w)) for all w in X and all t = 2 mod 4:", okc3)

    # ---- remark for m = 3: the invariant Phi of revision 1
    if invs == [3]:
        for X in (G, H):
            N = X.N
            cnt = 0
            r4 = Counter(); s6 = Counter()
            for y in range(N):
                if X.ords[y] == 4: r4[X.pw[2][y]] += 1
                if X.ords[y] == 6: s6[X.pw[4][y]] += 1
            for x in range(N):
                if X.ords[x] == 12 and r4[X.pw[6][x]] == 84 and s6[X.pw[4][x]] == 19: cnt += 1
            print(f"  remark (m=3): Phi({X.which}_B) = {cnt}")

if __name__ == '__main__':
    main()
