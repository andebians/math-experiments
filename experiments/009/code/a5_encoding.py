#!/usr/bin/env python3
"""A_5 encodes every non-degenerate 5-term class (exp. 009).

A_5: hub a, x1..x5, y2, y3, y4; edges a-xi, x1-y2, x2-y2, x3-y3, x4-y4, x5-y4,
y2-y3, y3-y4.  Construction family F (needs 2 in S; without 2 there are no
5-term solutions by parity):
  pentagon Z(2,3) = a x2 y2 y3 x3 a carries the solution: its edge terms are
  (w1, w2, w3, w4, w5) = a permutation of v, i.e.
     a=0, x2=w1, y2=w1+w2, y3=w1+w2+w3=-(w4+w5), x3=-w5;
  left rectangle alternating: x1=w2;
  right completion (rectangle a x4 y4 x5 alternating, y4=x4+x5):
     A_q (q in {2,-1,1/2}): x4=-w4, x5=(q-1)w5, y4=-w4+(q-1)w5, Q3=q w5
     D               : x4=-2w4, x5=w4, y4=-w4, Q3=w5
All edge differences are then +-2^k times some w_i, hence S-units.
Part 1 (proof): exact linear-algebra case analysis.  A point v (sum 0,
non-degenerate) is BAD if every (permutation, completion) has two equal
vertex values.  Forms that are (multiples of) proper subsums are non-zero by
non-degeneracy and are dropped.  Recursive splitting over the hyperplanes of
the cheapest live choice lists every subspace that can contain bad points.
Part 2 (check): realise all S={2,3} classes of the earlier probe; the class of
(1,1,1,1,-4) by the explicit realisation from the note."""
import sys
from fractions import Fraction as Fr
from itertools import permutations, combinations, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import is_sunit

# ---------- linear forms on Q^5 (coordinates v1..v5) ----------
def unit(i):
    e = [Fr(0)] * 5; e[i] = Fr(1); return e
def add(*fs):
    return [sum(c) for c in zip(*fs)]
def mul(c, f):
    return [c * a for a in f]

COMPLETIONS = {
    'A2':   lambda w: {'x4': mul(-1, w[3]), 'x5': w[4],                'y4': add(mul(-1, w[3]), w[4])},
    'A-1':  lambda w: {'x4': mul(-1, w[3]), 'x5': mul(-2, w[4]),       'y4': add(mul(-1, w[3]), mul(-2, w[4]))},
    'A1/2': lambda w: {'x4': mul(-1, w[3]), 'x5': mul(Fr(-1, 2), w[4]), 'y4': add(mul(-1, w[3]), mul(Fr(-1, 2), w[4]))},
    'D':    lambda w: {'x4': mul(-2, w[3]), 'x5': w[3],                'y4': mul(-1, w[3])},
}

def vertex_forms(perm, comp):
    w = [unit(perm[k]) for k in range(5)]          # w_k = v_{perm[k]}
    V = {'a': [Fr(0)] * 5, 'x2': w[0], 'x1': w[1], 'y2': add(w[0], w[1]),
         'y3': mul(-1, add(w[3], w[4])), 'x3': mul(-1, w[4])}
    V.update(COMPLETIONS[comp](w))
    return V

def classify(f):
    vals = set(f)
    if len(vals) == 1:
        return 'zero'          # vanishes on sum(v)=0 identically
    if len(vals) == 2:
        return 'auto'          # nonzero multiple of a proper subsum (mod sum): non-zero
    return 'form'

CHOICES = []
for perm in permutations(range(5)):
    for comp in COMPLETIONS:
        V = vertex_forms(perm, comp)
        forms, dead = [], False
        for (p, fp), (q, fq) in combinations(V.items(), 2):
            f = [a - b for a, b in zip(fp, fq)]
            c = classify(f)
            if c == 'zero':
                dead = True; break
            if c == 'form':
                forms.append(f)
        if not dead:
            CHOICES.append(((perm, comp), forms))

# ---------- exact row space ----------
def rref(rows):
    R = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(5):
        p = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        R[r] = [a / R[r][c] for a in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c] != 0:
                R[i] = [a - R[i][c] * b for a, b in zip(R[i], R[r])]
        piv.append(c); r += 1
    return R[:r], piv

def in_span(f, basis):
    R, piv = basis
    g = list(f)
    for row, c in zip(R, piv):
        if g[c] != 0:
            g = [a - g[c] * b for a, b in zip(g, row)]
    return all(a == 0 for a in g)

SUBSUMS = [[Fr(1) if i in T else Fr(0) for i in range(5)] for r in range(1, 5) for T in combinations(range(5), r)]
ONES = [Fr(1)] * 5
bad_spaces, nodes = [], [0]

def search(eqs):
    nodes[0] += 1
    B = rref(eqs)
    if len(B[0]) == 5:
        return
    if any(in_span(s, B) for s in SUBSUMS):
        return                      # every point of L is degenerate
    best = None
    for key, forms in CHOICES:
        if any(in_span(f, B) for f in forms):
            continue                # this choice fails on all of L
        if best is None or len(forms) < len(best[1]):
            best = (key, forms)
            if not forms:
                return              # L is covered entirely
    if best is None:
        bad_spaces.append(B)
        return
    for f in best[1]:
        search(eqs + [f])

search([ONES])
print(f"family F: {len(CHOICES)} live (permutation, completion) choices; search nodes {nodes[0]}; "
      f"subspaces that may contain bad points: {len(bad_spaces)}", flush=True)
for R, piv in bad_spaces:
    dim = 5 - len(R)
    # basis of the solution space
    free = [c for c in range(5) if c not in piv]
    sols = []
    for fc in free:
        v = [Fr(0)] * 5; v[fc] = Fr(1)
        for row, c in zip(R, piv):
            v[c] = -sum(row[j] * v[j] for j in free)
        sols.append(v)
    desc = [tuple(str(a) for a in s) for s in sols]
    exc = dim == 1 and sorted(a / min(sols[0], key=abs) for a in sols[0]) in ([-4, 1, 1, 1, 1], [-1, -1, -1, -1, 4])
    print(f"   bad subspace of dim {dim}: spanned by {desc}; exceptional class (1,1,1,1,-4): {exc}", flush=True)

# ---------- Part 2: explicit realisations ----------
EDGES = [('a', 'x1'), ('a', 'x2'), ('a', 'x3'), ('a', 'x4'), ('a', 'x5'), ('x1', 'y2'), ('x2', 'y2'),
         ('x3', 'y3'), ('x4', 'y4'), ('x5', 'y4'), ('y2', 'y3'), ('y3', 'y4')]
PENT = [('a', 'x2'), ('x2', 'y2'), ('y2', 'y3'), ('y3', 'x3'), ('x3', 'a')]

def realise(v, S):
    for (perm, comp), forms in CHOICES:
        V = vertex_forms(perm, comp)
        x = {k: sum(a * b for a, b in zip(f, v)) for k, f in V.items()}
        if len(set(x.values())) == 9 and all(is_sunit(x[q] - x[p], S) for p, q in EDGES):
            return x
    return None

def is_class(x, v):
    terms = sorted(x[q] - x[p] for p, q in PENT)
    return any(sorted(t / c for t in v) == sorted(t / terms[0] for t in terms) for c in v)

EXC = {'a': Fr(0), 'x1': Fr(-4), 'x2': Fr(1), 'y2': Fr(-3), 'y3': Fr(-2), 'x3': Fr(-1),
       'x4': Fr(4), 'x5': Fr(2), 'y4': Fr(6)}
assert len(set(EXC.values())) == 9 and all(is_sunit(EXC[q] - EXC[p], [2]) for p, q in EDGES)
assert is_class(EXC, (1, 1, 1, 1, -4))
print("exceptional class (1,1,1,1,-4): explicit S={2} realisation", {k: str(v) for k, v in EXC.items()},
      "- pentagon a x2 y2 y3 x3 has edge terms", [str(EXC[q] - EXC[p]) for p, q in PENT], flush=True)

S = [2, 3]
Bx = 2
U = sorted({sg * Fr(2) ** i * Fr(3) ** j for i in range(-Bx, Bx + 1) for j in range(-Bx, Bx + 1) for sg in (1, -1)})
def nondeg(v):
    return all(sum(v[i] for i in I) != 0 for r in range(1, 5) for I in combinations(range(5), r))
def canon(v):
    return min(tuple(sorted(a / b for a in v)) for b in v)
classes = {}
for v2, v3, v4 in product(U, repeat=3):
    v5 = -(1 + v2 + v3 + v4)
    v = (Fr(1), v2, v3, v4, v5)
    if v5 != 0 and is_sunit(v5, S) and nondeg(v):
        classes.setdefault(canon(v), v)
fail = [c for c, v in classes.items() if realise(v, S) is None]
print(f"S={S}, box {Bx}: {len(classes)} classes; family F realises {len(classes) - len(fail)}; "
      f"not by F: {[tuple(str(a) for a in c) for c in fail]}", flush=True)
