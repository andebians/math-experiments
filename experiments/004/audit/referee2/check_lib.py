#!/usr/bin/env python3
"""Second-round referee: (S1) and (S2) on SmallGroup(288,610) and SmallGroup(288,621) as exported from GAP
(export_lib.g).  Writes the explicit isomorphisms Gamma_t(610) -> Gamma_t(621), t = 0..11, to lib_bij.g for an
independent re-check with GAP's own arithmetic (verify_lib_bij.g)."""
from collections import Counter
import fg


def load(fname):
    with open(fname) as fh:
        lines = fh.read().split('\n')
    N = int(lines[0])
    vecs = [lines[1 + i] for i in range(N)]
    e = int(lines[1 + N])
    T = [list(map(int, lines[2 + N + i].split())) for i in range(N)]
    P = [list(map(int, lines[2 + 2 * N + t].split())) for t in range(12)]
    return dict(N=N, vecs=vecs, e=e, T=T, Pgap=P)


G = load('lib_288_610.txt')
H = load('lib_288_621.txt')
for name, g in (('610', G), ('621', H)):
    N, T, e = g['N'], g['T'], g['e']
    assoc = all(T[T[x][y]][z] == T[x][T[y][z]] for x in range(N) for y in range(N) for z in range(N))
    ident = all(T[e][x] == x == T[x][e] for x in range(N))
    inv = all(any(T[x][y] == e for y in range(N)) for x in range(N))
    # powers from the table, compared with GAP's
    P = [[e] * N]
    for t in range(1, 13):
        P.append([T[P[-1][x]][x] for x in range(N)])
    agree = all(P[t] == g['Pgap'][t] for t in range(12))
    per = all(P[12][x] == e for x in range(N))
    g['P'] = P[:12]
    g['ord'] = [next(t for t in range(1, 13) if P[t][x] == e) for x in range(N)]
    print(f"SmallGroup(288,{name}): table is a group (full associativity) {assoc and ident and inv}; "
          f"table powers = GAP powers for t = 0..11: {agree}; x^12 = 1 for all x: {per}", flush=True)
print("order statistics equal:", Counter(G['ord']) == Counter(H['ord']))

# (S1)
intern = {}
ok = True
bij = {}
for t in range(12):
    cG, cH = fg.canon(G['P'][t], intern), fg.canon(H['P'][t], intern)
    phi = fg.iso(G['P'][t], H['P'][t])
    ver = phi is not None and fg.verify(phi, G['P'][t], H['P'][t])
    ok = ok and cG == cH and ver
    bij[t] = phi
    print(f"  t = {t:2d}: canonical forms equal {cG == cH}; explicit isomorphism verified {ver}")
print("(S1) on the library groups, t = 0..11:", ok)
with open('lib_bij.g', 'w') as fh:
    fh.write('vecG := [' + ','.join('[' + v.replace(' ', ',') + ']' for v in G['vecs']) + '];\n')
    fh.write('vecH := [' + ','.join('[' + v.replace(' ', ',') + ']' for v in H['vecs']) + '];\n')
    fh.write('bij := [' + ',\n'.join('[' + ','.join(str(i + 1) for i in bij[t]) + ']' for t in range(12)) + '];\n')

# (S2)
for u in (3, 9):
    cols, ncol, rounds = fg.refine([[G['P'][2], G['P'][u]], [H['P'][2], H['P'][u]]])
    print(f"colour refinement of (x^2, x^{u}): {ncol} colours, {rounds} rounds; histograms equal: "
          f"{Counter(cols[0]) == Counter(cols[1])}")
# the invariant of the proof
for name, g in (('610', G), ('621', H)):
    r = Counter(g['P'][2])
    rv = [r[x] for x in range(g['N'])]
    rmax = max(rv)
    w0 = [x for x in range(g['N']) if rv[x] == rmax]
    S = [x for x in range(g['N']) if rv[x] == 12 and g['P'][3][x] == w0[0]]
    print(f"SmallGroup(288,{name}): r_max = {rmax} at {len(w0)} element(s); |S| = {len(S)}; "
          f"multiset r(w^2), w in S: {sorted(Counter(rv[g['P'][2][x]] for x in S).items())}")
    # Phi of Remark 11
    P, ordv = g['P'], g['ord']
    r4 = Counter(P[2][x] for x in range(g['N']) if ordv[x] == 4)
    s = Counter(P[4][x] for x in range(g['N']) if ordv[x] == 6)
    Phi = sum(1 for x in range(g['N']) if ordv[x] == 12 and r4[P[6][x]] == 84 and s[P[4][x]] == 19)
    print(f"   Phi (Remark 11) = {Phi}")
