"""Task 2c: the construction of Section 5 of gridhp.tex, implemented from the text of the note
only.  Wherever the text leaves a choice it is made at random:
  * the order of the even sides among themselves and of the odd sides among themselves
    ("We permute the sides so that n_1..n_k are even and n_{k+1}..n_r are odd"),
  * the order inside every fibre F(z) ("in any order whose last term is (1,...,1,z)").

Vectors are tuples of doubled centred coordinates, even sides first.
"""
import random
from itertools import product

from common import S_of, c_of


def P(n):
    """P(n) = (n-1, n-3, ...): decreasing sequence of the positive elements of C(n)."""
    return list(range(n - 1, 0, -2))


def C(n):
    return list(range(-(n - 1), n, 2))


def neg1(z):
    return tuple(-c for c in z)


def neg(Z):
    return [neg1(z) for z in Z]


def pm(Z):
    """Z^{+-} = (z1, -z1, z2, -z2, ...)"""
    out = []
    for z in Z:
        out.append(z)
        out.append(neg1(z))
    return out


def mp(Z):
    """Z^{-+} = (-Z)^{+-} = (-z1, z1, -z2, z2, ...)"""
    out = []
    for z in Z:
        out.append(neg1(z))
        out.append(z)
    return out


def reps(ms):
    """Lemma 'Representatives': returns (R(B), R*(B)) for B = C(m_1) x ... x C(m_q), all m_j odd."""
    q = len(ms)
    if q == 0:
        return [], []
    m = ms[0]
    Rp, _ = reps(ms[1:])  # R' = R(B')
    zero = (0,) * (q - 1)

    def Phi(Z):
        # replace each term z by the block (m-1,z),(m-3,z),...,(2,z)
        return [(c,) + z for z in Z for c in P(m)]

    R = Phi(neg(Rp) + [zero] + Rp[::-1]) + [(0,) + rho for rho in Rp]
    Rs = Phi(neg(Rp) + [zero] + Rp) + [(0,) + rho for rho in Rp[::-1]]
    return R, Rs


class Construction:
    def __init__(self, sides, rng, shuffle_sides=True, shuffle_fibres=True):
        self.sides = tuple(sides)
        r = len(sides)
        ev = [i for i in range(r) if sides[i] % 2 == 0]
        od = [i for i in range(r) if sides[i] % 2 == 1]
        if shuffle_sides:
            rng.shuffle(ev)
            rng.shuffle(od)
        self.perm = ev + od  # position -> original index of the side
        self.k = len(ev)
        self.q = len(od)
        self.r = r
        self.evens = [sides[i] for i in ev]
        self.odds = [sides[i] for i in od]
        self.rng = rng
        self.shuffle_fibres = shuffle_fibres
        self.zeroB = (0,) * self.q
        self.cplus = (1,) * self.k + self.zeroB
        self.a = 1
        for n in self.evens:
            self.a *= n // 2
        self.two_odd = (r == 2 and 2 in sides and len(od) == 1)
        self._ys = list(product(*[P(n) for n in self.evens])) if self.k >= 1 else None

    # ---- fibres over the even sides -------------------------------------------------
    def F(self, z):
        ones = (1,) * self.k
        ys = [y for y in self._ys if y != ones]
        assert len(ys) == self.a - 1
        if self.shuffle_fibres:
            self.rng.shuffle(ys)
        ys.append(ones)
        return [y + z for y in ys]

    def FF(self, Z):
        out = []
        for z in Z:
            out.extend(self.F(z))
        return out

    def G(self, L1, L2, L3):
        F0 = self.F(self.zeroB)
        assert F0[-1] == self.cplus
        Fcirc = F0[:-1]
        Y = self.FF(L1) + Fcirc + self.FF(L2)
        return [self.cplus] + mp(Y) + [neg1(self.cplus)] + pm(self.FF(L3))

    def nu(self, j, t):
        """change the sign of every coordinate except the j-th (j is 1-based)"""
        return tuple(c if i == j - 1 else -c for i, c in enumerate(t))

    # ---- Proposition 'lower' ----------------------------------------------------------
    def case(self):
        if self.k == 0:
            return "k=0"
        if self.two_odd:
            return "2xodd"
        if self.k == 1 and self.q == 0:
            return "k=1,q=0"
        if self.k == 1:
            return "k=1,q>=1"
        return "k>=2"

    def build(self, trace=None):
        k, q = self.k, self.q
        R, Rs = reps(self.odds)
        cs = self.case()
        if cs == "k=0":
            T = [self.zeroB] + pm(R)
        elif cs == "k=1,q=0":
            T = self.G([], [], [])
        elif cs == "k=1,q>=1":
            T = self.G(Rs, neg(Rs), [])
        elif cs == "2xodd":
            T = self.G(neg(R), [], R)
        else:
            T = self.G(neg(R), [], R)
            if trace is not None:
                trace.append(list(T))
            for j in range(1, k):
                T = T + [self.nu(j, t) for t in reversed(T)]
                if trace is not None:
                    trace.append(list(T))
        return T

    def to_original(self, T):
        out = []
        sides, perm, r = self.sides, self.perm, self.r
        for t in T:
            v = [0] * r
            for pos in range(r):
                i = perm[pos]
                v[i] = (t[pos] + sides[i] + 1) // 2
            out.append(tuple(v))
        return out


def check_box(sides, rng, shuffle_sides=True, shuffle_fibres=True):
    """Build the ordering and check: permutation of the box, length = S - c (|x-y| only)."""
    con = Construction(sides, rng, shuffle_sides, shuffle_fibres)
    T = con.build()
    order = con.to_original(T)
    N = 1
    for n in sides:
        N *= n
    if len(order) != N:
        return False, "wrong number of terms %d != %d" % (len(order), N)
    seen = set(order)
    if len(seen) != N:
        return False, "repeated vertices"
    for v in order:
        for i, n in enumerate(sides):
            if not (1 <= v[i] <= n):
                return False, "vertex outside box"
    L = 0
    prev = order[0]
    for v in order[1:]:
        for a, b in zip(prev, v):
            L += a - b if a > b else b - a
        prev = v
    want = S_of(sides) - c_of(sides)
    if L != want:
        return False, "length %d != S-c = %d" % (L, want)
    return True, ""
