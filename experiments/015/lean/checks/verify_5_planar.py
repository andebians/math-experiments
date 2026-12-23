"""Exact independent controls for the cyclic cubic and the sharp quartic."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from nf import NF, irreducible, rank, qrow, real_roots

if not __debug__:
    raise RuntimeError("assertions required")


def eval_poly(f, x):
    return sum(v*x**i for i, v in enumerate(f))


def disc(f):
    d, c, b, a = f
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d


f = [-20800, 6240, -156, 1]
g = [1, -4, 1, 1]
assert all(irreducible(poly) and real_roots(poly) == (3, True) for poly in (f, g))
assert eval_poly(f,52) > 0 > eval_poly(f,70)
assert disc(g) == 13**2
L = NF(g)
t = L.red([88,0,-12])
t2 = L.mul(t,t)
assert L.add(L.mul(t,t2),L.sc(-156,t2)) == L.add(L.sc(-6240,t),L.c(20800))
assert rank([L.c(1),t,t2]) == 3
s = L.add(L.sc(Q(3,4), t), L.c(-39))
U = [(Q(1),Q(0))]+[(Q(i,2),Q(j)) for i,j in product((1,-1),repeat=2)]
V = [(20*i,18*j) for i,j in product((1,-1),repeat=2)]
for S in [U,V]:
    assert rank([qrow(z) for z in S]) == len(S)
    assert rank([[1,x,y] for x,y in S]) == 3
for x,y in U:
    row = []
    for a,b in V:
        d = L.c(0)
        for coord, scale, target in [(x,t,a),(y,s,b)]:
            z = L.add(L.sc(coord,scale), L.c(-target))
            d = L.add(d,L.mul(L.mul(z,z),L.inv(scale)))
        assert L.israt(d)
        row.append(d[0])
    assert sorted(row) == ([64,64,144,144] if y == 0 else [9,49,81,121])
print("cyclic cubic: 20 edges, ranks (5,4), generator substitution, discriminant 169")


# Independent of NF. Indices encode the basis 1, sqrt(5), sqrt(7), sqrt(35).
def mul(x,y):
    out = [0]*4
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i^j] += a*b*(1,5,7,35)[i&j]
    return tuple(out)


def scale(n,x):
    return tuple(n*a for a in x)


def add(*args):
    return tuple(map(sum,zip(*args)))


def sub(x,y):
    return add(x,scale(-1,y))


def dist2(p,q):
    x,y = (sub(a,b) for a,b in zip(p,q))
    return add(mul(x,x),mul(y,y))


one,u,v = [tuple(int(i == j) for j in range(4)) for i in range(3)]
D = add(one,scale(-2,u),v)
D2 = mul(D,D)
zero = scale(0,one)
assert D2 != zero
B = [(scale(-1,one),one),(zero,u),(one,v)]
P = (sub(v,one),scale(-2,one))
for (x,y),expected in zip(B,(3,4,9)):
    assert dist2(P,(mul(x,D),mul(y,D))) == scale(expected,D2)
for q in map(Q,(-2,-1,0,1,2,Q(3,7))):
    assert [dist2((scale(q,one),zero),b) for b in B] == [
        scale(k,one) for k in ((q+1)**2+1,q*q+5,(q-1)**2+7)]
a = dist2(B[0],B[1])
b = dist2(B[0],B[2])
assert sub(scale(7,one),a) == scale(2,u)
assert sub(scale(12,one),b) == scale(2,v)
assert rank([one,a,b,mul(a,b)]) == 4
print("quartic: off-line squares 3,4,9, six axis samples, generated degree four")
