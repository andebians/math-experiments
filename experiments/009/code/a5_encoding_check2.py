#!/usr/bin/env python3
"""Independent checks for the A_5 encoding (exp. 009):
1. F7 = A_4 also realises the class (1,1,1,1,-4), with a NON-alternating left
   rectangle, so the exception in NOTE.md Satz 5 belongs to the alternating
   construction, not to F7.
2. Family F of code/a5_encoding.py on another S: all S={2,3,5} classes
   (exponents <= 1) except (1,1,1,1,-4) are realised; checked with the A_n
   generator's own edge list, independently of the hand-written one."""
import sys
from fractions import Fraction as Fr
from itertools import product, combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import is_sunit
from an_family_lib import A

# 1. F7 = A_4: a=0, x1..x4 = 1..4, y2 = 5, y3 = 6
V4, E4 = A(4)
x = {0: Fr(0), 1: Fr(-2), 2: Fr(1), 3: Fr(4), 4: Fr(-1), 5: Fr(2), 6: Fr(3)}
assert len(set(x.values())) == V4 and all(is_sunit(x[v] - x[u], [2]) for u, v in E4)
pent = [(0, 2), (2, 5), (5, 6), (6, 3), (3, 0)]          # a x2 y2 y3 x3 a
terms = [x[q] - x[p] for p, q in pent]
left = [x[1] - x[0], x[5] - x[1], x[2] - x[5], x[0] - x[2]]  # a x1 y2 x2 a
nonalt = all(left[i] + left[j] != 0 for i, j in combinations(range(4), 2))
print(f"F7 = A_4 (S={{2}}): realisation {({k: str(v) for k, v in x.items()})}; pentagon terms {[str(t) for t in terms]}; "
      f"left rectangle terms {[str(t) for t in left]} non-degenerate 4-block: {nonalt}", flush=True)

# 2. family F on S = {2,3,5}
import importlib.util
spec = importlib.util.spec_from_file_location("a5", __file__.rsplit('/', 1)[0] + "/a5_encoding.py")
src = open(spec.origin).read()
cut = src.index("# ---------- exact row space ----------")
ns = {'__file__': spec.origin, '__name__': 'a5_family'}
exec(compile(src[:cut], spec.origin, "exec"), ns)        # only the family definitions
CHOICES, vertex_forms = ns['CHOICES'], ns['vertex_forms']
V5, E5 = A(5)   # a=0, x1..x5=1..5, y2=6, y3=7, y4=8
name = {'a': 0, 'x1': 1, 'x2': 2, 'x3': 3, 'x4': 4, 'x5': 5, 'y2': 6, 'y3': 7, 'y4': 8}
def realise(v, S):
    for (perm, comp), forms in CHOICES:
        Vf = vertex_forms(perm, comp)
        y = {name[k]: sum(a * b for a, b in zip(f, v)) for k, f in Vf.items()}
        if len(set(y.values())) == V5 and all(is_sunit(y[q] - y[p], S) for p, q in E5):
            return y
    return None
S = [2, 3, 5]
U = sorted({sg * Fr(2) ** i * Fr(3) ** j * Fr(5) ** k for i, j, k in product(range(-1, 2), repeat=3) for sg in (1, -1)})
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
print(f"S={S}, exponents <= 1: {len(classes)} classes; family F realises {len(classes) - len(fail)}; "
      f"not by F: {[tuple(str(a) for a in c) for c in fail]}", flush=True)
