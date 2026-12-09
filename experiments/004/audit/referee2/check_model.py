#!/usr/bin/env python3
"""Second-round referee: checks of Section 3 of the note on the groups built from the definitions.

usage: check_model.py m_1 [m_2 ...]      (B = Z/m_1 x ... ; default 3)

Checks: tau_G, tau_H automorphisms of order 2; group axioms of Q and of G_B (full associativity);
s1, s2 homomorphisms; Lemma 9 (types, K, Z, squares, the rho table); Lemma 10 (power formula) for
-30 <= n <= 30; the exponent; formula (1) and the table of r; the table of n for t = 2 mod 4;
Theorem 1(a) for t = 0..exp-1 by exact canonical forms and by verified explicit isomorphisms;
the explicit bijections of the proof of Theorem 1(a) (cases 1-3); x^t = x^(t mod exp) for negative t;
Theorem 1(b) through the invariant of the proof for u = exp B and other odd multiples (also negative);
colour refinement of (G; x^2, x^u); the invariant Phi of Remark 11 (B = Z/3 only).
Writes the regular permutation representation to perm_<B>.g for GAP.
"""
import sys, math, itertools, time
from collections import Counter, defaultdict
import model as M
import fg

Bord = [int(a) for a in sys.argv[1:]] or [3]
m = math.prod(Bord)
expB = math.lcm(*Bord)
tag = 'x'.join(map(str, Bord))
out = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)


say(f"=== B = {' x '.join('Z/%d' % b for b in Bord)}, m = {m}, exp B = {expB}")

# ---------- Q_G, Q_H ----------
for v in 'GH':
    say(f"tau_{v} is an automorphism of K0 of order 2: {M.check_aut(M.TAU[v])}")
Qs = {}
for v in 'GH':
    Qel, qmul, qone = M.make_Q(v)
    assoc = all(qmul(qmul(x, y), z) == qmul(x, qmul(y, z)) for x in Qel for y in Qel for z in Qel)
    ident = all(qmul(qone, x) == x == qmul(x, qone) for x in Qel)
    invs = all(any(qmul(x, y) == qone for y in Qel) for x in Qel)
    hom = all(M.s1(qmul(x, y)) == M.s1(x) * M.s1(y) and M.s2(qmul(x, y)) == M.s2(x) * M.s2(y) for x in Qel for y in Qel)
    say(f"Q_{v}: group axioms {assoc and ident and invs}; s1, s2 homomorphisms {hom}")
    Qs[v] = (Qel, qmul, qone)

# Lemma 9
def qpow(qmul, qone, q, n):
    r = qone
    for _ in range(n):
        r = qmul(r, q)
    return r

z0 = ((2, 0, 0), 0); z1 = ((0, 1, 0), 0); z2 = ((2, 1, 0), 0); one_q = ((0, 0, 0), 0)
Zset = {one_q: '1', z0: 'z0', z1: 'z1', z2: 'z2'}
lemma9 = {}
for v in 'GH':
    Qel, qmul, qone = Qs[v]
    K = [q for q in Qel if M.qtype(q) == (1, 1)]
    Kexp = {((i, j1, j2), 0) for i in (0, 2) for j1 in range(2) for j2 in range(2)}
    ok_K = set(K) == Kexp and all(qmul(q, q) == qone for q in K)
    ok_sq = all(qmul(q, q) in Zset for q in Qel)
    ok_4 = all(qpow(qmul, qone, q, 4) == qone for q in Qel)
    types = Counter(M.qtype(q) for q in Qel)
    rho = {}
    for sig in [(1, -1), (-1, 1), (-1, -1)]:
        rho[sig] = dict(sorted(Counter(Zset[qmul(q, q)] for q in Qel if M.qtype(q) == sig).items()))
    lemma9[v] = rho
    say(f"Lemma 9, Q_{v}: K = <c^2,k1,k2> and squares of K trivial: {ok_K}; all squares in Z: {ok_sq}; q^4 = 1: {ok_4}; "
        f"type sizes {dict(types)}")
    say(f"   rho: (+,-) {rho[(1,-1)]}   (-,+) {rho[(-1,1)]}   (-,-) {rho[(-1,-1)]}")
exp_table = {'G': {(1, -1): {'1': 4, 'z0': 4}, (-1, 1): {'z1': 4, 'z2': 4}, (-1, -1): {'z0': 8}},
             'H': {(1, -1): {'1': 4, 'z1': 4}, (-1, 1): {'z0': 4, 'z2': 4}, (-1, -1): {'z0': 8}}}
say("Lemma 9 table as in the note:", all(lemma9[v][s] == exp_table[v][s] for v in 'GH' for s in exp_table[v]))

# ---------- G_B, H_B ----------
grp = {}
for v in 'GH':
    t0 = time.time()
    elems, mul, one, aux = M.make_G(v, Bord)
    idx, T = M.table(elems, mul)
    N = len(elems)
    e = idx[one]
    # associativity, full for N <= 300, otherwise for all x, y and 40 random z
    assoc = True
    import random
    rnd = random.Random(7)
    zs = range(N) if N <= 300 else rnd.sample(range(N), 40)
    for x in range(N):
        Tx = T[x]
        for y in range(N):
            Txy = T[Tx[y]]
            Ty = T[y]
            for z in zs:
                if Txy[z] != Tx[Ty[z]]:
                    assoc = False
                    break
            if not assoc:
                break
        if not assoc:
            break
    inv = M.inverse_from_table(T, e)
    say(f"{v}_B: order {N} (32 m^2 = {32*m*m}); associative {assoc}; every element invertible {None not in inv} "
        f"({time.time()-t0:.1f}s)")
    grp[v] = dict(elems=elems, mul=mul, one=one, aux=aux, idx=idx, T=T, N=N, e=e, inv=inv)

def nu(n, s):
    if s == 1:
        return n
    return 1 if n % 2 else 0

# Lemma 10
for v in 'GH':
    g = grp[v]; T, e, inv, elems, idx = g['T'], g['e'], g['inv'], g['elems'], g['idx']
    Qel, qmul, qone = Qs[v]
    bscal = g['aux']['bscal']
    def qpow_any(q, n):
        if n < 0:
            q = next(r for r in Qel if qmul(q, r) == qone); n = -n
        return qpow(qmul, qone, q, n)
    ok = True
    for x in range(g['N']):
        (a1, a2), q = elems[x]
        for n in range(-30, 31):
            lhs = M.power_any(T, e, inv, x, n)
            rhs = idx[((bscal(nu(n, M.s1(q)), a1), bscal(nu(n, M.s2(q)), a2)), qpow_any(q, n))]
            if lhs != rhs:
                ok = False
    say(f"Lemma 10 (power formula) in {v}_B for all x and -30 <= n <= 30: {ok}")

# exponent and periodicity in t
E = 4 * expB
for v in 'GH':
    g = grp[v]
    P = M.powers_from_table(g['T'], g['e'], E + 1)
    g['P'] = P[:E]
    allone = all(P[E][x] == g['e'] for x in range(g['N']))
    orders = []
    for x in range(g['N']):
        o = next(t for t in range(1, E + 1) if P[t][x] == g['e'])
        orders.append(o)
    g['ord'] = orders
    negok = all(M.power_any(g['T'], g['e'], g['inv'], x, t) == g['P'][t % E][x]
                for x in range(g['N']) for t in range(-2 * E, 0))
    say(f"{v}_B: x^{E} = 1 for all x: {allone}; max element order {max(orders)}; exponent {math.lcm(*orders)}; "
        f"x^t = x^(t mod {E}) for all x and -{2*E} <= t < 0: {negok}")
say("order statistics equal:", Counter(grp['G']['ord']) == Counter(grp['H']['ord']), sorted(Counter(grp['G']['ord']).items()))

# ---------- formula (1), table of r ----------
def decode(v, x):
    (a1, a2), q = grp[v]['elems'][x]
    return a1, a2, q

zeroB = grp['G']['aux']['zeroB']
for v in 'GH':
    g = grp[v]
    r = Counter(g['P'][2])
    g['r'] = [r[x] for x in range(g['N'])]
    rho = lemma9[v]
    ok1 = ok2 = True
    for x in range(g['N']):
        b1, b2, z = decode(v, x)
        if M.qtype(z) != (1, 1):
            ok1 = ok1 and g['r'][x] == 0
            continue
        zn = Zset.get(z)
        def R(sig):
            return rho[sig].get(zn, 0) if zn else 0
        val = 8 * (z == one_q) + R((1, -1)) * m * (b2 == zeroB) + R((-1, 1)) * m * (b1 == zeroB) \
            + R((-1, -1)) * m * m * (b1 == zeroB and b2 == zeroB)
        ok1 = ok1 and g['r'][x] == val
        # the table
        if v == 'G':
            tab = {'1': 8 + 4*m*(b2 == zeroB), 'z0': 4*m*(b2 == zeroB) + 8*m*m*(b1 == zeroB and b2 == zeroB),
                   'z1': 4*m*(b1 == zeroB), 'z2': 4*m*(b1 == zeroB)}
        else:
            tab = {'1': 8 + 4*m*(b2 == zeroB), 'z0': 4*m*(b1 == zeroB) + 8*m*m*(b1 == zeroB and b2 == zeroB),
                   'z1': 4*m*(b2 == zeroB), 'z2': 4*m*(b1 == zeroB)}
        ok2 = ok2 and g['r'][x] == (tab[zn] if zn else 0)
    rmax = max(g['r'])
    tops = [x for x in range(g['N']) if g['r'][x] == rmax]
    say(f"{v}_B: formula (1) holds: {ok1}; table of r holds: {ok2}; max r = {rmax} (8m^2+4m = {8*m*m+4*m}) "
        f"attained {len(tops)} time(s) at {decode(v, tops[0])}")
    g['w0'] = tops[0]

# ---------- Theorem 1(a): exact canonical forms and explicit isomorphisms ----------
intern = {}
allok = True
for t in range(E):
    cG = fg.canon(grp['G']['P'][t], intern)
    cH = fg.canon(grp['H']['P'][t], intern)
    phi = fg.iso(grp['G']['P'][t], grp['H']['P'][t])
    ver = phi is not None and fg.verify(phi, grp['G']['P'][t], grp['H']['P'][t])
    allok = allok and (cG == cH) and ver
    say(f"  t = {t:2d}: canonical forms equal {cG == cH}; explicit isomorphism found and verified {ver}; "
        f"{len(cG)} components")
say(f"Theorem 1(a) for all t mod {E} (hence all t in Z): {allok}")

# ---------- the bijections of the proof of Theorem 1(a) ----------
QG, QH = Qs['G'][0], Qs['H'][0]
def qinv(v, q):
    Qel, qmul, qone = Qs[v]
    return next(r for r in Qel if qmul(q, r) == qone)
beta = {}
for sig in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
    for_v = {}
    for v in 'GH':
        Ls = [q for q in Qs[v][0] if M.qtype(q) == sig]
        fixed = sorted([q for q in Ls if qinv(v, q) == q], key=lambda q: (q != one_q, q))
        pairs = []
        seen = set()
        for q in sorted(Ls):
            if q in seen or qinv(v, q) == q:
                continue
            pairs.append((q, qinv(v, q))); seen.add(q); seen.add(qinv(v, q))
        for_v[v] = (fixed, pairs)
    (fG, pG), (fH, pH) = for_v['G'], for_v['H']
    assert len(fG) == len(fH) and len(pG) == len(pH), (sig, len(fG), len(fH))
    for a, b in zip(fG, fH):
        beta[a] = b
    for (a, a2), (b, b2) in zip(pG, pH):
        beta[a] = b; beta[a2] = b2
say("beta: bijection, type preserving, beta(1)=1, beta(q^-1)=beta(q)^-1:",
    len(set(beta.values())) == 32 and all(M.qtype(q) == M.qtype(beta[q]) for q in QG) and beta[one_q] == one_q
    and all(beta[qinv('G', q)] == qinv('H', beta[q]) for q in QG))
gG, gH = grp['G'], grp['H']
def F_case12(x):
    a1, a2, q = decode('G', x)
    return gH['idx'][((a1, a2), beta[q])]
Kset = {q for q in QG if M.qtype(q) == (1, 1)}
def F_case3(t):
    # F on X by sigma_a, then extension by matching the preimages outside X
    F = [None] * gG['N']
    for x in range(gG['N']):
        a1, a2, q = decode('G', x)
        if q in Kset:
            qq = q
            if (a1, a2) != (zeroB, zeroB):
                qq = {z0: z1, z1: z0}.get(q, q)
            F[x] = gH['idx'][((a1, a2), qq)]
    PG, PH = gG['P'][t], gH['P'][t]
    outG = defaultdict(list); outH = defaultdict(list)
    for x in range(gG['N']):
        if decode('G', x)[2] not in Kset:
            outG[PG[x]].append(x)
        if decode('H', x)[2] not in Kset:
            outH[PH[x]].append(x)
    ok_n = True
    for w in range(gG['N']):
        if F[w] is None:
            continue
        if len(outG[w]) != len(outH[F[w]]):
            ok_n = False
        for x, y in zip(outG[w], outH[F[w]]):
            F[x] = y
    return F, ok_n
proof_ok = True
for t in range(E):
    if t % 4 == 2:
        F, ok_n = F_case3(t)
    else:
        F = [F_case12(x) for x in range(gG['N'])]; ok_n = True
    ver = None not in F and fg.verify(F, gG['P'][t], gH['P'][t])
    proof_ok = proof_ok and ver and ok_n
    say(f"  proof bijection, t = {t:2d} (case {'3' if t % 4 == 2 else ('1' if t % 2 else '2')}): "
        f"n_G(w) = n_H(F(w)) {ok_n}; bijective and commutes with x^t {ver}")
say("bijections of the proof of Theorem 1(a) valid for all t mod", E, ":", proof_ok)

# ---------- Theorem 1(b) ----------
def invariant_b(v, u):
    g = grp[v]
    w0 = g['w0']
    S = [x for x in range(g['N']) if g['r'][x] == 4 * m and g['P'][u % E][x] == w0]
    return len(S), sorted(Counter(g['r'][g['P'][2][x]] for x in S).items())
for u in sorted({expB, -expB, 3 * expB, 5 * expB, -3 * expB, 7 * expB}):
    iG, iH = invariant_b('G', u), invariant_b('H', u)
    say(f"  u = {u}: S_G: {iG[0]} elements, r(w^2) multiset {iG[1]};  S_H: {iH[0]} elements, r(w^2) multiset {iH[1]}; "
        f"different: {iG != iH}")

for u in sorted({expB, 3, 9} if expB == 3 else {expB}):
    cols, ncol, rounds = fg.refine([[gG['P'][2], gG['P'][u % E]], [gH['P'][2], gH['P'][u % E]]])
    hG, hH = Counter(cols[0]), Counter(cols[1])
    say(f"colour refinement of (G; x^2, x^{u}) on G_B and H_B jointly: {ncol} colours after {rounds} rounds; "
        f"histograms equal: {hG == hH}; colours present in one group only: "
        f"{sorted((set(hG) ^ set(hH)))[:10]}")
# all pairs of exponents
sep = []
for t1 in range(E):
    for t2 in range(t1 + 1, E):
        cols, ncol, rounds = fg.refine([[gG['P'][t1], gG['P'][t2]], [gH['P'][t1], gH['P'][t2]]])
        if Counter(cols[0]) != Counter(cols[1]):
            sep.append((t1, t2))
say("pairs (t1, t2) mod exp separated by colour refinement:", sep)
cols, ncol, rounds = fg.refine([[gG['P'][t] for t in range(E)], [gH['P'][t] for t in range(E)]])
say(f"all power maps together: {ncol} colours; histograms equal: {Counter(cols[0]) == Counter(cols[1])}")

# ---------- Remark 11: Phi ----------
if Bord == [3]:
    for v in 'GH':
        g = grp[v]
        P, ordv = g['P'], g['ord']
        r4 = Counter(P[2][x] for x in range(g['N']) if ordv[x] == 4)
        s = Counter(P[4][x] for x in range(g['N']) if ordv[x] == 6)
        Phi = sum(1 for x in range(g['N']) if ordv[x] == 12 and r4[P[6][x]] == 84 and s[P[4][x]] == 19)
        # involutions commuting with a nonzero element of B x 0
        T = g['T']
        y = g['idx'][(((1,), (0,)), one_q)]
        invcomm = sum(1 for x in range(g['N']) if ordv[x] == 2 and T[x][y] == T[y][x])
        say(f"Remark 11, {v}_B: Phi = {Phi}; involutions commuting with (1,0;1): {invcomm} (7+4m = {7+4*m}); "
            f"max r4 = {max(r4.values())}, max s = {max(s.values())}")

# ---------- export for GAP ----------
gens = []
for v in 'GH':
    g = grp[v]
    one_b = tuple(1 if i == 0 else 0 for i in range(len(Bord)))
    gl = [((one_b, zeroB), one_q), ((zeroB, one_b), one_q)]
    # further generators of B x B if B is not cyclic
    for j in range(1, len(Bord)):
        ej = tuple(1 if i == j else 0 for i in range(len(Bord)))
        gl += [((ej, zeroB), one_q), ((zeroB, ej), one_q)]
    gl += [((zeroB, zeroB), ((1, 0, 0), 0)), ((zeroB, zeroB), ((0, 1, 0), 0)), ((zeroB, zeroB), ((0, 0, 1), 0)),
           ((zeroB, zeroB), ((0, 0, 0), 1))]
    perms = []
    for h in gl:
        hi = g['idx'][h]
        perms.append([g['T'][x][hi] + 1 for x in range(g['N'])])
    gens.append(perms)
with open(f'perm_{tag}.g', 'w') as fh:
    for v, perms in zip('GH', gens):
        fh.write(f'gens{v} := [\n')
        fh.write(',\n'.join('PermList([' + ','.join(map(str, p)) + '])' for p in perms))
        fh.write('];\n')
say(f"wrote perm_{tag}.g")
