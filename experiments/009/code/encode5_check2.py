#!/usr/bin/env python3
"""Explicit 5-term encodings (exp. 009), S = {2,3}.
For every class (up to order and scaling) of non-degenerate solutions of
v1+...+v5 = 0 found in an exponent box, try to build a realisation whose
critical 5-cycle sum is that solution:
  F7       : x6=0, x0=s0, x1=t0, x4=s0+t0, x2=s2, x3=t2, x5=s2+t2;  s0+t0+u-s2-t2=0
  H?B@`zI  : rectangle 5-0-8-1 (x5=0,x0=s,x1=t,x8=s+t), path 5-7-4-8 (x7=e,x4=e+g,
             x8-x4=h), s+t-e-g-h=0; rectangle 7-2-6-3 on the diagonal 7-6 and edge
             8-6 need sigma+tau-f = g+h (finitely many explicit choices)
  H?AFCp{  : rectangles 8-1-6-2 and 8-3-7-4 (x8=0), x5=d, x0=c+d, x0-x6=a, x0-x7=b;
             s0+t0+a-c-d=0 and s2+t2+b = c+d (explicit choices)
A class fails only if every role assignment and every choice collides."""
import sys
from fractions import Fraction as Fr
from itertools import permutations, product, combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import is_sunit

S = [2, 3]
B = int(sys.argv[1]) if len(sys.argv) > 1 else 2
U = sorted({sg * Fr(2) ** a * Fr(3) ** b for a in range(-B, B + 1) for b in range(-B, B + 1) for sg in (1, -1)})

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

COEF = [(Fr(1), 0), (Fr(-1), 0), (Fr(2), 0), (Fr(-2), 0), (Fr(1, 2), 0), (Fr(-1, 2), 0)]
COEF += [(0, a) for a, _ in COEF]
def choices():           # triples (p, q, r) of multiples of g or h with p + q - r = g + h
    out = []
    for p, q, r in product(COEF, repeat=3):
        if p[0] + q[0] - r[0] == 1 and p[1] + q[1] - r[1] == 1:
            out.append((p, q, r))
    return out
CH = choices()
def lin(c, g, h):
    return c[0] * g + c[1] * h

def valid(x, edges):
    return len(set(x.values())) == len(x) and all(is_sunit(x[b] - x[a], S) for a, b in edges)

F7E = [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6)]
def f7(v):
    for s0, t0, u, m2, m3 in permutations(v):
        x = {6: Fr(0), 0: s0, 1: t0, 4: s0 + t0, 2: -m2, 3: -m3, 5: -m2 - m3}
        if x[5] - x[4] == u and valid(x, F7E):
            return True
    return False

BZE = [(0, 5), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (6, 8)]
def bz(v):               # s + t - e - g - h = 0  <=>  (s, t, -e, -g, -h) is the solution
    for s, t, me, mg, mh in permutations(v):
        e, g, h = -me, -mg, -mh
        base = {5: Fr(0), 0: s, 1: t, 8: s + t, 7: e, 4: e + g}
        if len(set(base.values())) < 6:
            continue
        for p, q, r in CH:
            sig, tau = lin(p, g, h), lin(q, g, h)
            x = dict(base); x[2] = e + sig; x[3] = e + tau; x[6] = e + sig + tau
            if valid(x, BZE):
                return True
    return False

AFE = [(0, 5), (0, 6), (0, 7), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8)]
def af(v):               # s0 + t0 + a - c - d = 0  <=>  (s0, t0, a, -c, -d)
    for s0, t0, a, mc, md in permutations(v):
        c, d = -mc, -md
        base = {8: Fr(0), 1: s0, 2: t0, 6: s0 + t0, 5: d, 0: c + d}
        if len(set(base.values())) < 6:
            continue
        for p, q, r in CH:  # s2 + t2 - (-b) = c + d, coefficients in c, d
            s2, t2, b = lin(p, c, d), lin(q, c, d), -lin(r, c, d)
            x = dict(base); x[3] = s2; x[4] = t2; x[7] = s2 + t2
            if valid(x, AFE):
                return True
    return False

print(f"S={S}, box {B}: {len(classes)} classes of non-degenerate 5-term solutions; {len(CH)} explicit completion choices")
for name, f in (("F7", f7), ("H?B@`zI", bz), ("H?AFCp{", af)):
    fails = [c for c, v in classes.items() if not f(v)]
    print(f"{name}: realised {len(classes) - len(fails)}/{len(classes)}; failing classes: "
          f"{[tuple(str(a) for a in c) for c in fails]}", flush=True)
