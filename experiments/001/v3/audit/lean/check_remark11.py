#!/usr/bin/env python3
"""Audit: the orderings of Remark 11 (revised note), read from gridhp.tex, checked against the
definitions of the note (1-based coordinates; lambda = sum of minima over clashes; classes
{sigma, -sigma}); independent of Lean."""
import re, hashlib
from check_tables import note_S, note_c, note_class, note_d, note_lambda, note_w

texb = open('../../paper/gridhp.tex', 'rb').read()
print("note sha256:", hashlib.sha256(texb).hexdigest())
tex = texb.decode('utf-8')
i = tex.index(r'\begin{remark}[Necessary and sufficient conditions]'); j = tex.index(r'\end{remark}', i)
rem = tex[i:j]
rows = re.findall(r'\$\(((?:\d\d,)+\d\d)\)\$\s*&\s*violates only \(E(\d)\),\s*&\s*length \$(\d+)\$', rem)
opt = re.findall(r'the ordering \$\(((?:\d\d,)+\d\d)\)\$ is optimal', rem)
sides = (2, 4); k = 2
M = note_S(sides) - note_c(sides)
print("box 2x4: S - c =", M)
def analyse(s):
    P = [tuple(int(c) for c in w) for w in s.split(',')]
    assert sorted(P) == sorted((a, b) for a in (1, 2) for b in (1, 2, 3, 4)), "not an ordering"
    steps = list(zip(P, P[1:]))
    L = sum(note_d(u, v) for u, v in steps)
    e1 = note_w(sides, P[0]) == k and note_w(sides, P[-1]) == k
    ch = [note_class(sides, u) != note_class(sides, v) for u, v in steps]
    e2 = sum(ch) == 2 ** (k - 1) - 1
    e3 = all(note_lambda(sides, u, v) == 0 for (u, v), c in zip(steps, ch) if not c)
    e4 = all(note_lambda(sides, u, v) == 1 for (u, v), c in zip(steps, ch) if c)
    return L, [e1, e2, e3, e4], [note_lambda(sides, u, v) for u, v in steps]
ok = True
for s, e, length in rows:
    L, es, lam = analyse(s)
    violated = [i + 1 for i, x in enumerate(es) if not x]
    good = (violated == [int(e)] and L == int(length) and L < M)
    ok &= good
    print(f"({s}): length {L} (note: {length}); violated conditions: {violated} (note: only E{e}); losses {lam}  {'OK' if good else 'MISMATCH'}")
for s in opt:
    L, es, lam = analyse(s)
    good = (L == M and all(es))
    ok &= good
    P = s.split(',')
    print(f"({s}): length {L} = M: {L == M}; (E1)-(E4): {es}; losses {lam}  {'OK' if good else 'MISMATCH'}")
print(len(rows), "counterexamples and", len(opt), "optimal ordering found in the remark;", "all OK" if ok and len(rows) == 4 and len(opt) == 1 else "PROBLEM")
