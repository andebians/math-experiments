#!/usr/bin/env python3
"""Second-round referee: brute-force test of Proposition 23(i) and of the invariant I5 of code/elab_orbits.py.

For every multiplicity function m : F_2^k -> Z_{>=0} with sum n (all functions, not only orbit representatives)
the group G(m) = F_p^n : C_2^k is built explicitly (b acts on the j-th coordinate by chi_{v_j}(b) = (-1)^{v_j.b},
the multiset {v_j} being m).  Computed for each group:
  * the ~5 class: exact canonical forms of Gamma_t for t = 0 .. 2p-1 (the exponent divides 2p);
  * my own d-multiset {dim C_A(b)} and r-multiset {r(c) : c in A}, by brute force on the group;
  * the invariant I5 of the package program (its function `invariants`, loaded without running the search);
  * the GL(k,2)-orbit of m (union-find over the transvections, glorbits.py).
Checks: I5 = (n, my d-multiset without b = 1, my r-multiset); the partition into ~5 classes equals the partition by
(d, r) multisets (Proposition 23(i)); and equals the partition into GL(k,2)-orbits (no separating pair, and the
orbits are the classes of the two multisets) in these small ranges.
usage: test_elab.py p k nmax
"""
import sys, itertools, io, contextlib
from collections import Counter, defaultdict
import fg

p, k, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
CODE = '../../code/elab_orbits.py'
saved = sys.argv
sys.argv = ['elab_orbits.py', str(p), str(k), '0']
ns = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(open(CODE).read(), CODE, 'exec'), ns)
sys.argv = saved
pkg_invariants = ns['invariants']

NP = 2 ** k
def dot(a, b): return bin(a & b).count('1') & 1

import glorbits
_LABELS = {}
def orbit_key(vec):
    n = sum(vec)
    if n not in _LABELS:
        allv = []
        for comb in itertools.combinations_with_replacement(range(NP), n):
            v = [0] * NP
            for c in comb:
                v[c] += 1
            allv.append(tuple(v))
        _LABELS[n] = glorbits.orbit_labels(allv, k)
    return _LABELS[n][tuple(vec)]

def build(vec):
    chars = [v for v in range(NP) for _ in range(vec[v])]
    n = len(chars)
    A = list(itertools.product(range(p), repeat=n))
    elems = [(a, b) for a in A for b in range(NP)]
    idx = {x: i for i, x in enumerate(elems)}
    def act(b, a):
        return tuple((-x) % p if dot(chars[j], b) else x for j, x in enumerate(a))
    def mul(x, y):
        (a, b), (a2, b2) = x, y
        ba2 = act(b, a2)
        return (tuple((s + t) % p for s, t in zip(a, ba2)), b ^ b2)
    one = (tuple([0] * n), 0)
    P = [[idx[one]] * len(elems)]
    cur = [one] * len(elems)
    for t in range(1, 2 * p):
        cur = [mul(cur[i], elems[i]) for i in range(len(elems))]
        P.append([idx[c] for c in cur])
    # d(b) and r(c) by brute force
    d = {b: sum(1 for a in A if act(b, a) == a) for b in range(NP)}
    d = {b: (round(__import__('math').log(v, p))) for b, v in d.items()}
    assert all(p ** d[b] == sum(1 for a in A if act(b, a) == a) for b in range(NP))
    r = Counter()
    for a in A:
        St = [b for b in range(1, NP) if act(b, a) == a]
        r[sum(p ** (n - d[b]) for b in St)] += 1
    return P, d, r

def vecs(n):
    for comb in itertools.combinations_with_replacement(range(NP), n):
        v = [0] * NP
        for c in comb:
            v[c] += 1
        yield tuple(v)

allok = True
for n in range(1, nmax + 1):
    intern = {}
    data = []
    for vec in vecs(n):
        P, d, r = build(vec)
        key5 = tuple(fg.canon(P[t], intern) for t in range(2 * p))
        I5, _ = pkg_invariants(vec)
        mine = (n, tuple(sorted(d[b] for b in range(1, NP))), tuple(sorted(r.items())))
        data.append((vec, key5, I5, mine, orbit_key(vec)))
    i5_ok = all(I5 == mine for _, _, I5, mine, _ in data)
    def partition(j):
        cl = defaultdict(set)
        for i, row in enumerate(data):
            cl[row[j]].add(i)
        return sorted(sorted(s) for s in cl.values())
    p5, pI5, porb = partition(1), partition(2), partition(4)
    ok = i5_ok and p5 == pI5 == porb
    allok = allok and ok
    print(f"p={p} k={k} n={n}: {len(data)} functions; I5 (package) = my brute-force (n, d, r): {i5_ok}; "
          f"#~5 classes (canonical forms of all Gamma_t) {len(p5)}, #I5 classes {len(pI5)}, #GL-orbits {len(porb)}; "
          f"partitions equal: {p5 == pI5 == porb}", flush=True)
print("RESULT:", allok)
