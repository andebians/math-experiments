import sys, itertools; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from nf import El, E, J, rank
from fractions import Fraction as Fr
T = E*E; U = T.inv(); s2 = T - U; z8 = (1 + J)/s2
es = [None, E*J, -E, -E*J, E.inv()*z8, E.inv()*z8**3, E.inv()*z8**5, E.inv()*z8**7, E]
a = [None] + [(es[k] - E).inv() for k in range(1, 8)]
ab = [None] + [x.conj() for x in a[1:]]
def lam_dim(S):
    S = list(S); i0 = S[0]; rows = []
    for jj in S[1:]:
        b = a[jj]-a[i0]; bb = b.conj()
        br = (b+bb)*Fr(1,2); bi = (b-bb)*(J*2).inv()
        assert br == br.conj() and bi == bi.conj()  # real and imaginary parts lie in F = Q(e8)
        const = a[jj]*ab[jj] - a[i0]*ab[i0]
        for comp in range(1, 8):
            row = []
            for coef in (br, bi):
                for t in range(8):
                    basis = El([Fr(1) if s == t else Fr(0) for s in range(8)])
                    row.append((-2*coef*basis).re[comp])
            row.append(-const.re[comp]); rows.append(row)
    rk = rank([r[:-1] for r in rows]); rka = rank(rows)
    return None if rka > rk else 16 - rk
def collinear3(i, j, k):
    u = (a[j] - a[i]) * (a[k] - a[i]).conj()
    return u == u.conj()          # Im((a_j-a_i) conj(a_k-a_i)) = 0
def on_a_line(S):
    return all(collinear3(*t) for t in itertools.combinations(S, 3))
TRIPLES = {t for t in itertools.combinations(range(1, 8), 3) if collinear3(*t)}
print("collinear triples:", sorted(TRIPLES))
assert TRIPLES == {(1, 2, 3), (1, 5, 7), (2, 4, 5), (2, 6, 7), (3, 4, 6)}
from collections import Counter
# Only subsets not contained in a line are tabulated: for them Cramer's rule puts P in F^2,
# so the Q-linear system below is exact.  The 5 collinear triples are excluded.
EXPECTED = {3: {2: 30}, 4: {None: 30, 1: 5}, 5: {None: 21}, 6: {None: 7}, 7: {None: 1}}
for size in range(3, 8):
    c = Counter()
    for S in itertools.combinations(range(1, 8), size):
        if on_a_line(S):
            assert size == 3
            continue
        c[lam_dim(S)] += 1
    print(size, dict(c))
    assert dict(c) == EXPECTED[size], size
print("OK: subset table matches")
