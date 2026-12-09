#!/usr/bin/env python3
"""Second-round referee: Proposition 24 (a) <=> (c) in small cases, with GAP's IdGroup.

For all multiplicity functions m with sum n, G(m) = F_p^n : C_2^k is built in GAP as the faithful affine matrix
group {x -> x diag(D_b, E_b) + (a, 0)}, D_b = diag(chi_{v_j}(b)), E_b = diag((-1)^(b_i)) (makes B act faithfully
even when its action on A is not faithful).  Isomorphism classes (by IdGroup) are compared with the GL(k,2)-orbits
computed by union-find over the transvections (glorbits.py).
usage: gap_iso_test.py p k n
"""
import sys, itertools, subprocess
from collections import defaultdict

GAP = 'gap'
p, k, n = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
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

vecs = []
for comb in itertools.combinations_with_replacement(range(NP), n):
    v = [0] * NP
    for c in comb:
        v[c] += 1
    vecs.append(tuple(v))

dim = n + k + 1
lines = [f'F := GF({p});', 'res := [];']
for idx, vec in enumerate(vecs):
    chars = [v for v in range(NP) for _ in range(vec[v])]
    gens = []
    for i in range(k):
        b = 1 << i
        diag = [(-1 if dot(chars[j], b) else 1) for j in range(n)] + [(-1 if j == i else 1) for j in range(k)] + [1]
        rows = []
        for r in range(dim):
            rows.append('[' + ','.join(f'{diag[r]}' if c == r else '0' for c in range(dim)) + ']')
        gens.append('[' + ','.join(rows) + ']*One(F)')
    for j in range(n):
        rows = []
        for r in range(dim):
            if r == dim - 1:
                rows.append('[' + ','.join('1' if (c == j or c == dim - 1) else '0' for c in range(dim)) + ']')
            else:
                rows.append('[' + ','.join('1' if c == r else '0' for c in range(dim)) + ']')
        gens.append('[' + ','.join(rows) + ']*One(F)')
    lines.append(f'G := Group([{",".join(gens)}]);')
    lines.append(f'if Size(G) <> {p ** n * 2 ** k} then Print("SIZE ERROR {idx}\\n"); fi;')
    lines.append(f'Add(res, IdGroup(G));')
lines.append('for i in [1 .. Length(res)] do Print(i - 1, " ", res[i][1], " ", res[i][2], "\\n"); od;')
lines.append('QUIT;')
fname = f'gap_iso_{p}_{k}_{n}.g'
open(fname, 'w').write('\n'.join(lines) + '\n')
out = subprocess.run([GAP, '-q', '-A', '-b', fname], capture_output=True, text=True, timeout=580).stdout
ids = {}
for line in out.splitlines():
    parts = line.split()
    if len(parts) == 3 and parts[0].isdigit():
        ids[int(parts[0])] = (int(parts[1]), int(parts[2]))
    elif line.strip():
        print('GAP:', line)
assert len(ids) == len(vecs), (len(ids), len(vecs))
byorb = defaultdict(set); byid = defaultdict(set)
for i, vec in enumerate(vecs):
    byorb[orbit_key(vec)].add(i)
    byid[ids[i]].add(i)
same = sorted(map(sorted, byorb.values())) == sorted(map(sorted, byid.values()))
print(f"p={p} k={k} n={n}: {len(vecs)} functions, {len(byorb)} GL({k},2)-orbits, {len(byid)} isomorphism types "
      f"(IdGroup); partitions equal: {same}")
