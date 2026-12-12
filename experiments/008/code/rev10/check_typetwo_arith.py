import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from nf import El, E, J, numeric, rank
from fractions import Fraction as Fr
T = E*E; U = T.inv(); s2 = T - U
assert s2*s2 == 2
z8 = (1 + J)/s2
es = [None]*9
es[8] = E; es[1] = E*J; es[2] = -E; es[3] = -E*J
es[4] = E.inv()*z8; es[5] = E.inv()*z8**3; es[6] = E.inv()*z8**5; es[7] = E.inv()*z8**7
for k in range(1, 9):
    target = T*T if k in (1, 2, 3, 8) else -(U*U)
    assert es[k]**4 == target, k
a = [None] + [(es[k] - E).inv() for k in range(1, 8)]
ab = [None] + [x.conj() for x in a[1:]]
print("anchors (numeric):")
for k in range(1, 8):
    print(k, numeric(a[k]))
irr = []
for p in range(1, 8):
    for q in range(p+1, 8):
        d = (a[p]-a[q])*(ab[p]-ab[q])
        assert not any(d.im)
        if not d.is_rational():
            irr.append((p, q))
print("pairs with irrational squared distance:", len(irr), "of 21")
# rational structure: P=(x,y), x,y in Q(e) (real subfield).  s_j - s_1 = -2(x*br + y*bi) + |a_j|^2-|a_1|^2 must be rational
rows = []
for jj in range(2, 8):
    b = a[jj]-a[1]; bb = b.conj()
    br = (b+bb)*Fr(1, 2); bi = (b-bb)*(J*2).inv()
    const = a[jj]*ab[jj] - a[1]*ab[1]
    # coefficient vectors: map x (8 rational coords) -> -2*br*x ; only re parts nonzero
    for comp in range(1, 8):   # coordinates e^1..e^7 must vanish
        row = []
        for t in range(8):
            basis = El([Fr(1) if s == t else Fr(0) for s in range(8)])
            row.append((-2*br*basis).re[comp])
        for t in range(8):
            basis = El([Fr(1) if s == t else Fr(0) for s in range(8)])
            row.append((-2*bi*basis).re[comp])
        row.append(-const.re[comp])  # augmented: A v = -const
        rows.append(row)
coef = [r[:-1] for r in rows]
rk = rank(coef); rka = rank(rows)
print("rational-structure system: unknowns 16, rank", rk, "augmented rank", rka)
print("dimension of the Q-affine set Lambda_A:", ("empty" if rka > rk else 16 - rk))

assert len(irr) == 21 and rk == 16 and rka == 17, "Ex 4.42 arithmetic check changed"
print("OK: B(A) is empty for the Example 4.42 configuration")
