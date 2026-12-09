#!/usr/bin/env python3
"""Referee A -- independent count of the ~5-classes (isomorphism of Gamma_t for all t) among the
1987 non-nilpotent groups in order-multiset classes of size >= 2 below order 288, from power
tables exported by export_pw.g (own code).  Also checks the pairs named in Section 8 of the note."""
import sys
from collections import Counter, defaultdict

def read(fn):
    groups = []
    with open(fn) as fh:
        cur = None
        for line in fh:
            if line.startswith('G'):
                _, n, i, c, e, N = line.split()
                cur = dict(n=int(n), i=int(i), c=int(c), e=int(e), N=int(N), pw=[])
                groups.append(cur)
            else:
                cur['pw'].append([int(a) for a in line.split()])
    for g in groups:
        assert len(g['pw']) == g['N'] == g['n']
    return groups

INTERN = {}
def tid_of(key):
    v = INTERN.get(key)
    if v is None:
        v = len(INTERN); INTERN[key] = v
    return v

def canon(f):
    n = len(f)
    deg = [0] * n
    for y in f: deg[y] += 1
    children = defaultdict(list)
    stack = [x for x in range(n) if deg[x] == 0]
    removed = [False] * n
    while stack:
        x = stack.pop()
        removed[x] = True
        y = f[x]
        children[y].append(tid_of(('T', tuple(sorted(children.pop(x, ()))))))
        deg[y] -= 1
        if deg[y] == 0: stack.append(y)
    comps = []
    seen = [False] * n
    for x in range(n):
        if not removed[x] and not seen[x]:
            cyc = []
            y = x
            while not seen[y]:
                seen[y] = True
                cyc.append(tid_of(('T', tuple(sorted(children.pop(y, ()))))))
                y = f[y]
            L = len(cyc)
            comps.append(min(tuple(cyc[i:] + cyc[:i]) for i in range(L)))
    comps.sort()
    return tid_of(('G', tuple(comps)))

def signature(g):
    pw, e = g['pw'], g['e']
    sig = []
    for t in range(e):
        f = [p[t % len(p)] for p in pw]
        sig.append(canon(f))
    return tuple(sig)

def refine_power_structure(g, h):
    """colour refinement on the disjoint union w.r.t. all power maps simultaneously.
    A power-preserving bijection preserves: the order, the colour sequence (col(x^k))_k,
    and the multiset of colours of the elements y having x as a power."""
    pws = [g['pw'], [[a + g['N'] for a in p] for p in h['pw']]]
    pw = pws[0] + pws[1]
    n = len(pw)
    roots = defaultdict(list)
    for y in range(n):
        for k, x in enumerate(pw[y]):
            roots[x].append((y, k))
    col = [len(p) for p in pw]
    ncol = len(set(col))
    while True:
        intern = {}
        new = [0] * n
        for x in range(n):
            key = (col[x], tuple(col[y] for y in pw[x]), tuple(sorted((col[y], k) for y, k in roots[x])))
            v = intern.get(key)
            if v is None:
                v = len(intern); intern[key] = v
            new[x] = v
        col = new
        if len(intern) == ncol: break
        ncol = len(intern)
    return Counter(col[:g['N']]) == Counter(col[g['N']:]), ncol

if __name__ == '__main__':
    groups = read('pw_min.txt')
    print("groups read:", len(groups), " classes:", len({g['c'] for g in groups}),
          " orders:", len({g['n'] for g in groups}))
    byclass = defaultdict(list)
    for g in groups:
        byclass[g['c']].append((signature(g), g['n'], g['i']))
        g['pw'] = None
    n5 = 0
    sepcount = Counter()
    for c, lst in byclass.items():
        sigs = defaultdict(list)
        for s, n, i in lst: sigs[s].append(i)
        n5 += len(sigs)
        reps = list(sigs)
        for a in range(len(reps)):
            for b in range(a + 1, len(reps)):
                t = next(t for t in range(len(reps[a])) if reps[a][t] != reps[b][t])
                sepcount[t] += 1
    print("number of ~5-classes among these groups:", n5)
    print("pairs of distinct ~5-classes inside a common order-multiset class:", sum(sepcount.values()),
          " smallest separating t (t: count):", dict(sorted(sepcount.items())))
    # Section 8
    S = {(g['n'], g['i']): g for g in read('pw_sec8.txt')}
    sig = {k: signature(g) for k, g in S.items()}
    for a, b in [((288,610),(288,621)), ((432,95),(432,96)), ((486,165),(486,166)), ((486,103),(486,236)),
                 ((486,105),(486,177)), ((486,105),(486,238)), ((486,177),(486,238))]:
        same5 = sig[a] == sig[b]
        eq, nc = refine_power_structure(S[a], S[b])
        print(f"  {a} vs {b}: Gamma_t isomorphic for all t mod exponent: {same5};"
              f" colour refinement on the full power structure: {'NOT separated' if eq else 'SEPARATED => not ~2'} ({nc} colours)")
