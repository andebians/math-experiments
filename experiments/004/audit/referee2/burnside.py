#!/usr/bin/env python3
"""Second-round referee: number of GL(k,2)-orbits on multiplicity functions m : F_2^k -> Z_{>=0} with sum n
(Burnside's lemma, from the cycle types in glcycles.txt), compared with the per-level orbit counts printed in
the package's logs elab_orbits_<p>_<k>_<nmax>.log."""
import re, sys, glob, os
from collections import defaultdict
from fractions import Fraction

LOGDIR = '../../logs'
classes = defaultdict(list)
for line in open('glcycles.txt'):
    k, size, ct = line.split()
    classes[int(k)].append((int(size), list(map(int, ct.split(',')))))


def series(cyc, nmax):
    """coefficients of prod_{l in cyc} 1/(1 - x^l) up to x^nmax"""
    c = [1] + [0] * nmax
    for l in cyc:
        for i in range(l, nmax + 1):
            c[i] += c[i - l]
    return c


def orbit_counts(k, nmax):
    order = sum(s for s, _ in classes[k])
    tot = [0] * (nmax + 1)
    for size, cyc in classes[k]:
        assert sum(cyc) == 2 ** k
        c = series(cyc, nmax)
        for n in range(nmax + 1):
            tot[n] += size * c[n]
    assert all(t % order == 0 for t in tot)
    return [t // order for t in tot]


allok = True
for f in sorted(glob.glob(os.path.join(LOGDIR, 'elab_orbits_*.log'))):
    p, k, nmax = map(int, re.findall(r'elab_orbits_(\d+)_(\d+)_(\d+)\.log', f)[0])
    logged = {}
    total = None
    for line in open(f):
        mm = re.match(r'\s+n=(\d+): (\d+) orbits, (\d+) ~5 classes, collisions: (\d+)', line)
        if mm:
            logged[int(mm.group(1))] = (int(mm.group(2)), int(mm.group(3)), int(mm.group(4)))
        mt = re.search(r'(\d+) orbits in total, collisions: (\d+)', line)
        if mt:
            total = (int(mt.group(1)), int(mt.group(2)))
    oc = orbit_counts(k, nmax)
    agree = all(logged[n][0] == oc[n] for n in range(1, nmax + 1))
    classes_eq = all(logged[n][1] == logged[n][0] and logged[n][2] == 0 for n in range(1, nmax + 1))
    complete = sorted(logged) == list(range(1, nmax + 1)) and total is not None
    sumok = total is not None and total[0] == sum(oc[1:]) and total[1] == 0
    ok = agree and classes_eq and complete and sumok
    allok = allok and ok
    bad = [(n, logged[n][0], oc[n]) for n in range(1, nmax + 1) if logged[n][0] != oc[n]]
    print(f"{os.path.basename(f)}: levels 1..{nmax} present {complete}; orbit counts = Burnside {agree} {bad[:3]}; "
          f"#~5 classes = #orbits and 0 collisions at every level {classes_eq}; total {total} = sum Burnside "
          f"{sum(oc[1:])}: {sumok}")
print("ALL AGREE:", allok)
