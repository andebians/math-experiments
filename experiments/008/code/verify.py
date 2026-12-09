#!/usr/bin/env python3
"""
verify.py -- exact checks for the note "Rational distances between two planar point sets".
Python standard library only (fractions).  Every check is exact; nothing is floating point.

  [1] the identity (x-a)^2+(y-b)^2 = (z-alpha)(w-conj(alpha)) and the trilateration formulas
      (Section 3)
  [2] the divisor of f_i on a line or circle: zeros at the anchor and at its mirror image
      (Lemma 4.6), on random exact examples, and the resulting sets of odd points
      (Proposition 4.7)
  [3] Example 7.2: two infinite sets on a circle with all cross distances rational and no
      rational distance inside either set; the product rule of Proposition 7.1
  [4] Example 7.3: three collinear anchors and infinitely many points of a perpendicular line at
      rational distance from all three (duplication formula, exact identities)
  [5] Example 7.4: a line with four exceptional points; 24 rational points on the curve of
      genus one s^2 = xi^2 + 49, t^2 = xi^2 + 576 (more than the 16 allowed for a torsion group
      by Mazur's theorem, which is quoted, not checked)
  [6] Example 7.5: a circle with its centre and a pair of inverse points; the quartic
      Y^2 = 25 tau^4 + 274 tau^2 + 25 and 38 rational points on it
  [7] the numerical inequalities of Sections 4 and 5 on small cases (the general statements
      are proved in the Lean file CrossDist/Counting.lean), the case distinction in the proof
      of Proposition 5.2, and the seven collinear anchors of Remark 5.4
  [8] the incidence bound |G(A)| <= 4 for eight points (exhaustive over incidence patterns);
      this was Lemma 6.1 of revisions 1 and 2 and is superseded by [10]
  [9] Section 10 (revision 2): the polynomial H of Proposition 10.2, which certifies the size
      condition for the coordinate r_i, and the sum of the absolute values of its coefficients;
      the relation between the forms dz^dw and dx^dy
 [10] Lemma 6.1 in the form of revision 3 (|G(A)| <= 2 for |A| >= 8, with the description of
      the possible pairs): the two examples of Remark 6.2, and an exhaustive computation of
      G(A) for all 8-point subsets of a symmetric set of 13 lattice points and for families of
      sets built to be adapted to two curves.  The lemma itself is proved in the Lean file
      CrossDist/AdaptedCount.lean; this is a check of the statement on examples.
"""
import itertools
import random
import sys
from fractions import Fraction as Fr
from math import isqrt

OK = 0
FAIL = 0


def check(label, cond, info=""):
    global OK, FAIL
    if cond:
        OK += 1
        print("  ok    %s %s" % (label, info))
    else:
        FAIL += 1
        print("  FAIL  %s %s" % (label, info))


# ---------------------------------------------------------------- exact helpers
def is_square_int(n):
    return n >= 0 and isqrt(n) ** 2 == n


def rat_sqrt(q):
    """square root of a non-negative rational if it is rational, else None"""
    q = Fr(q)
    if q < 0:
        return None
    if is_square_int(q.numerator) and is_square_int(q.denominator):
        return Fr(isqrt(q.numerator), isqrt(q.denominator))
    return None


class Q2:
    """elements a + b*sqrt(m) of Q(sqrt(m)), m a fixed squarefree integer"""
    __slots__ = ("a", "b", "m")

    def __init__(self, a, b=0, m=2):
        self.a, self.b, self.m = Fr(a), Fr(b), m

    def _c(self, o):
        return o if isinstance(o, Q2) else Q2(o, 0, self.m)

    def __add__(self, o):
        o = self._c(o)
        return Q2(self.a + o.a, self.b + o.b, self.m)

    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b, self.m)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return Q2(self.a * o.a + self.m * self.b * o.b, self.a * o.b + self.b * o.a, self.m)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = self._c(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b, self.m))

    def is_rational(self):
        return self.b == 0

    def __repr__(self):
        return "%s%+s*sqrt(%d)" % (self.a, self.b, self.m)


class GQ:
    """Gaussian rationals a + b*i"""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    @staticmethod
    def c(o):
        return o if isinstance(o, GQ) else GQ(o)

    def __add__(self, o):
        o = GQ.c(o)
        return GQ(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return GQ(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-GQ.c(o))

    def __rsub__(self, o):
        return GQ.c(o) - self

    def __mul__(self, o):
        o = GQ.c(o)
        return GQ(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def conj(self):
        return GQ(self.a, -self.b)

    def norm(self):
        return self.a * self.a + self.b * self.b

    def inv(self):
        n = self.norm()
        return GQ(self.a / n, -self.b / n)

    def __truediv__(self, o):
        return self * GQ.c(o).inv()

    def __eq__(self, o):
        if isinstance(o, str):          # the sentinel INF
            return False
        o = GQ.c(o)
        return self.a == o.a and self.b == o.b

    def __ne__(self, o):
        return not self.__eq__(o)

    def __hash__(self):
        return hash((self.a, self.b))

    def iszero(self):
        return self.a == 0 and self.b == 0

    def __repr__(self):
        return "(%s%+si)" % (self.a, self.b)


INF = "inf"


class Mobius:
    """z -> (p z + q)/(r z + s) over the Gaussian rationals, with values in GQ or INF"""

    def __init__(self, p, q, r, s):
        self.p, self.q, self.r, self.s = map(GQ.c, (p, q, r, s))
        assert not (self.p * self.s - self.q * self.r).iszero()

    def __call__(self, z):
        if isinstance(z, str):          # z is INF
            return INF if self.r.iszero() else self.p / self.r
        den = self.r * z + self.s
        if den.iszero():
            return INF
        return (self.p * z + self.q) / den

    def inverse(self):
        return Mobius(self.s, -self.q, -self.r, self.p)


def rnd(k=6):
    return Fr(random.randint(-k, k), random.randint(1, k))


# ---------------------------------------------------------------- [1]
def check_1():
    print("[1] isotropic coordinates and trilateration")
    random.seed(1)
    good = True
    for _ in range(200):
        x, y, a, b = GQ(rnd(), rnd()), GQ(rnd(), rnd()), rnd(), rnd()   # complex point, real anchor
        i = GQ(0, 1)
        z, w, al = x + i * y, x - i * y, GQ(a, b)
        lhs = (x - a) * (x - a) + (y - b) * (y - b)
        rhs = (z - al) * (w - al.conj())
        good &= (lhs == rhs)
    check("(x-a)^2+(y-b)^2 = (z-alpha)(w-conj alpha), 200 random complex points", good)
    good = True
    for _ in range(200):
        pts = [(rnd(), rnd()) for _ in range(3)]
        (u0, v0), (u1, v1), (u2, v2) = pts
        D = (u0 - u1) * (v0 - v2) - (v0 - v1) * (u0 - u2)
        if D == 0:
            continue
        x, y = rnd(9), rnd(9)
        r2 = [(x - u) ** 2 + (y - v) ** 2 for (u, v) in pts]
        s1 = r2[0] - r2[1] - (u0 ** 2 + v0 ** 2 - u1 ** 2 - v1 ** 2)
        s2 = r2[0] - r2[2] - (u0 ** 2 + v0 ** 2 - u2 ** 2 - v2 ** 2)
        X = ((v0 - v1) * s2 - (v0 - v2) * s1) / (2 * D)
        Y = ((u0 - u2) * s1 - (u0 - u1) * s2) / (2 * D)
        good &= (X == x and Y == y)
    check("trilateration formulas recover the point (the polynomials polX, polY of the Lean file)", good)


# ---------------------------------------------------------------- [2]
def reflect_line(p, P0, dirv):
    """mirror image of the complex number p in the line through P0 with direction dirv"""
    # sigma(z) = P0 + (dirv/conj(dirv)) * conj(z - P0)
    return P0 + (dirv / dirv.conj()) * (p - P0).conj()


def invert_circle(p, c, rho2):
    """inversion in the circle |z-c|^2 = rho2 (INF for p = c)"""
    if isinstance(p, str):          # p is INF
        return c
    if p == c:
        return INF
    return c + GQ(rho2) / (p - c).conj()


def odd_points(M, e, anchors):
    """Set of points of the z-line at which some f_i = (z-a_i)(M(z)-conj a_i) has odd order.
    div f_i = [a_i] + [M^{-1}(conj a_i)] - [inf] - [e],  e = M^{-1}(inf)."""
    Minv = M.inverse()
    odd = set()
    for a in anchors:
        div = {}
        for pt, mult in ((a, 1), (Minv(a.conj()), 1), (INF, -1), (e, -1)):
            div[pt] = div.get(pt, 0) + mult
        assert sum(div.values()) == 0
        odd |= {pt for pt, mult in div.items() if mult % 2}
    return odd


def check_2():
    print("[2] divisors of the functions f_i on lines and circles")
    random.seed(2)
    good_m = good_l = good_c = True
    nl = nc = 0
    for trial in range(400):
        if trial % 2 == 0:      # a line through P0 with direction dirv:  w = lam z + mu
            P0, dirv = GQ(rnd(), rnd()), GQ(rnd(), rnd())
            if dirv.iszero():
                continue
            lam = dirv.conj() / dirv
            mu = P0.conj() - lam * P0
            M = Mobius(lam, mu, 0, 1)
            sigma = lambda p: reflect_line(p, P0, dirv)
            on = [P0 + dirv * rnd() for _ in range(random.randint(0, 5))]
            kind = "line"
        else:                    # the circle |z-c|^2 = rho2:  w = conj(c) + rho2/(z-c)
            c = GQ(rnd(), rnd())
            if trial % 4 == 1:
                rho2 = Fr(random.randint(1, 9), random.randint(1, 5))
            else:
                rho2 = Fr(random.randint(1, 5), random.randint(1, 4)) ** 2
            M = Mobius(c.conj(), GQ(rho2) - c.conj() * c, 1, -c)
            sigma = lambda p: invert_circle(p, c, rho2)
            # rational points of the circle through a rational parametrisation need rho rational;
            # use points c + rho2/(conj(t)) * ... : take t on the circle via stereographic map
            on = []
            rho = rat_sqrt(rho2)
            if rho is not None:
                for _ in range(random.randint(0, 5)):
                    t = rnd()
                    on.append(c + GQ(rho) * GQ(1 - t * t, 2 * t) / GQ(1 + t * t))
            kind = "circle"
        e = M.inverse()(INF)
        # M maps the curve to its conjugate: M(z) = conj(z) on the curve
        for p in on:
            good_m &= (M(p) == p.conj())
        off = []
        while len(off) < random.randint(0, 3):
            p = GQ(rnd(), rnd())
            if M(p) != p.conj():
                off.append(p)
        # mirror images: M^{-1}(conj a) = sigma(a)
        Minv = M.inverse()
        for p in off + on:
            good_m &= (Minv(p.conj()) == sigma(p))
        # add mirror images and (for circles) the centre with probability 1/2
        extra = []
        if off and random.random() < 0.5:
            extra.append(sigma(off[0]))
        if kind == "circle" and random.random() < 0.5:
            extra.append(c)
        anchors = on + off + [x for x in extra if x != INF]
        odd = odd_points(M, e, anchors)
        # prediction of Proposition 4.7
        offs = [a for a in anchors if M(a) != a.conj()]
        if kind == "line":
            pred = set()
            for a in offs:
                pred |= {a, sigma(a)}
            good_l &= (odd == pred)
            nl += 1
        else:
            pred = set()
            if any(M(a) == a.conj() for a in anchors) or any(a != c for a in offs):
                pred |= {INF, c}
            for a in offs:
                if a != c:
                    pred |= {a, sigma(a)}
            good_c &= (odd == pred)
            nc += 1
    check("M(z) = conj(z) on the curve and M^{-1}(conj a) = mirror image of a", good_m)
    check("odd points on a line = off-line anchors and their mirror images", good_l, "(%d random cases)" % nl)
    check("odd points on a circle = {inf, centre} and the off-circle anchors other than the centre "
          "with their inverses", good_c, "(%d random cases)" % nc)


# ---------------------------------------------------------------- [3]
def conic_points(count, D, which):
    """rational points on D x^2 + y^2 = 1 (which='A': returns (x, y)) or on p^2 + D q^2 = 1
    (which='B': returns (p, q) = (y, x)), from the lines through (0, 1)"""
    out, seen = [], set()
    cands = [Fr(a, b) for b in range(1, 14) for a in range(-13, 14) if a != 0]
    for t in cands:
        s_ = Fr(2) / (D * t * t + 1)          # x = t s, y = 1 - s
        x, y = t * s_, 1 - s_
        assert D * x * x + y * y == 1
        pt = (x, y) if which == "A" else (y, x)
        # (x, y) and (-x, -y) give the same point of the circle: keep one of them
        if pt not in seen and (-pt[0], -pt[1]) not in seen:
            seen.add(pt)
            out.append(pt)
        if len(out) == count:
            break
    return out


def circle_family(D, NA, NB):
    """Example 7.2 for the squarefree integer D > 1: points of the circle |zeta| = 1/2.
    A: zeta = u^2/2, u = sqrt(D) x + i y, D x^2 + y^2 = 1;  B: zeta = v^2/2, v = p + i sqrt(D) q,
    p^2 + D q^2 = 1.  A point is stored as (real part in Q, imaginary part in Q(sqrt D), data)."""
    A, B = [], []
    for (x, y) in conic_points(NA, D, "A"):
        A.append(((D * x * x - y * y) / 2, Q2(0, x * y, D), (x, y)))
    for (p, q) in conic_points(NB, D, "B"):
        B.append(((p * p - D * q * q) / 2, Q2(0, p * q, D), (p, q)))
    return A, B


def d2(P, Q):
    """squared distance, an element of Q(sqrt D)"""
    dx = P[0] - Q[0]
    dy = P[1] - Q[1]
    return dy * dy + dx * dx


def check_3():
    print("[3] Example 7.2 (two sets on the circle of radius 1/2) and Proposition 7.1")
    for D, NA, NB in ((2, 40, 40), (3, 12, 12), (5, 12, 12), (6, 12, 12), (7, 12, 12)):
        A, B = circle_family(D, NA, NB)
        on_circle = all((P[1] * P[1] + P[0] * P[0]) == Fr(1, 4) for P in A + B)
        distinct = len({(P[0], P[1].a, P[1].b) for P in A + B}) == len(A) + len(B)
        cross = True
        for P in A:
            for Q in B:
                v = d2(P, Q)
                x, y = P[2]
                p, q = Q[2]
                cross &= v.is_rational() and rat_sqrt(v.a) == abs(y * p - D * x * q)
        # distances inside A and inside B: the square is rational, equal to D times a rational
        # square, and non-zero; hence the distance is an irrational number (D is squarefree, D > 1)
        inner = True
        for S in (A, B):
            for P, Q in itertools.combinations(S, 2):
                v = d2(P, Q)
                inner &= v.is_rational() and v.a != 0 and rat_sqrt(v.a / D) is not None \
                    and rat_sqrt(v.a) is None
        # product rule: |a a'| * |b b'| is rational
        prod = True
        for P, Q in itertools.combinations(A[:8], 2):
            for R, S in itertools.combinations(B[:8], 2):
                prod &= rat_sqrt(d2(P, Q).a * d2(R, S).a) is not None
        check("D = %d: %d + %d distinct points on the circle; all %d cross distances rational "
              "(= |y p - D x q|); all distances inside A and inside B in Q*sqrt(D), irrational; "
              "products |aa'||bb'| rational" % (D, len(A), len(B), len(A) * len(B)),
              on_circle and distinct and cross and inner and prod)
    A, B = circle_family(2, 2, 2)
    # the points displayed in the note
    x, y = Fr(2, 3), Fr(1, 3)
    a = ((2 * x * x - y * y) / 2, Q2(0, x * y, 2))
    p, q = Fr(1, 3), Fr(2, 3)
    b = ((p * p - 2 * q * q) / 2, Q2(0, p * q, 2))
    check("the pair displayed in the note: a = (7/18, 2 sqrt2/9), b = (-7/18, 2 sqrt2/9), |ab| = 7/9",
          a[0] == Fr(7, 18) and a[1] == Q2(0, Fr(2, 9), 2) and b[0] == Fr(-7, 18)
          and b[1] == Q2(0, Fr(2, 9), 2) and rat_sqrt(d2(a, b).a) == Fr(7, 9))


# ---------------------------------------------------------------- [4]
def v2(q):
    """2-adic valuation of a non-zero rational"""
    q = Fr(q)
    n, d, v = q.numerator, q.denominator, 0
    while n % 2 == 0:
        n //= 2
        v += 1
    while d % 2 == 0:
        d //= 2
        v -= 1
    return v


def check_4():
    print("[4] Example 7.3 (three collinear anchors, points on a perpendicular line)")
    # anchors (0,1), (0,5), (0,7); the point (xi, 0) has squared distances xi^2 + 1, xi^2 + 25,
    # xi^2 + 49.  With N = 24: we need rationals s, x, t with x^2 - s^2 = N = t^2 - x^2; then
    # xi^2 = s^2 - 1.
    N = 24
    # polynomial identities behind the duplication map x -> (x^4 + N^2)/(2 x s t):
    #   (x^4 + N^2)^2 +- 4 N x^2 (x^4 - N^2) = (x^4 +- 2 N x^2 - N^2)^2
    # (degree 8 in x, degree 4 in N: equality on a 9 x 5 grid proves the identity)
    ok = True
    for xv in range(-6, 7):
        for Nv in range(-3, 4):
            for sgn in (1, -1):
                lhs = (xv ** 4 + Nv ** 2) ** 2 + sgn * 4 * Nv * xv ** 2 * (xv ** 4 - Nv ** 2)
                rhs = (xv ** 4 + sgn * 2 * Nv * xv ** 2 - Nv ** 2) ** 2
                ok &= (lhs == rhs)
    check("(x^4+N^2)^2 +- 4N x^2 (x^4-N^2) = (x^4 +- 2N x^2 - N^2)^2 on a 13 x 7 grid "
          "(hence identically)", ok)
    s_, x, t = Fr(1), Fr(5), Fr(7)
    ok = (x * x - s_ * s_ == N and t * t - x * x == N)
    sols = [(s_, x, t)]
    for _ in range(7):
        den = 2 * x * s_ * t
        s_, x, t = (x ** 4 - 2 * N * x * x - N * N) / den, (x ** 4 + N * N) / den, \
                   (x ** 4 + 2 * N * x * x - N * N) / den
        s_, x, t = abs(s_), abs(x), abs(t)
        ok &= (x * x - s_ * s_ == N and t * t - x * x == N)
        sols.append((s_, x, t))
    check("seven duplications starting from (s, x, t) = (1, 5, 7) give solutions of "
          "x^2 - s^2 = 24 = t^2 - x^2", ok)
    check("first duplication: (s, x, t) = (1151/70, 1201/70, 1249/70)",
          sols[1] == (Fr(1151, 70), Fr(1201, 70), Fr(1249, 70)))
    vals = [v2(x) for (_, x, _) in sols]
    check("2-adic valuations of x along the orbit: %s (strictly decreasing, so the solutions "
          "are pairwise different)" % vals, all(vals[i] > vals[i + 1] for i in range(len(vals) - 1)))
    # |s| >= 1 is needed for a real point (xi^2 = s^2 - 1).  It fails for some members of the
    # orbit; the note uses: if |s| < 1, then the next solution has |s'| > 1151/70.
    small = [i for i, (s_, _, _) in enumerate(sols) if abs(s_) < 1]
    ok = (len(small) > 0 and small[-1] + 1 < len(sols)
          and all(abs(sols[i + 1][0]) > Fr(1151, 70) for i in small))
    check("|s| < 1 occurs in the orbit (after %s duplications) and is followed by "
          "|s'| > 1151/70, as claimed in the note" % ", ".join(str(i) for i in small), ok)
    # if |s| < 1 then the next |s'| = (2 N^2 - s^4)/(2 |s| x t) > (2*576 - 1)/(2*5*7) > 1
    check("bound used in the note: (2*24^2 - 1)/(2*5*7) = 1151/70 > 1", Fr(2 * 576 - 1, 70) > 1)
    s_, x, t = sols[1]
    u = s_ * s_ - 1
    ok = (u == Fr(1319901, 4900) and rat_sqrt(u) is None and u > 0
          and all(rat_sqrt(u + c * c) == r for c, r in zip((1, 5, 7), (s_, x, t))))
    check("xi^2 = 1319901/4900 is positive and not a rational square; the distances from "
          "(xi, 0) to (0,1), (0,5), (0,7) are 1151/70, 1201/70, 1249/70", ok)


# ---------------------------------------------------------------- [5]
def check_5():
    print("[5] Example 7.4 (a line with four exceptional points)")
    # anchors (0, +-p), (0, +-q) and points (x, 0) with x^2+p^2 and x^2+q^2 rational squares
    found = {}
    for p, q in ((Fr(8), Fr(15)), (Fr(3), Fr(4)), (Fr(5), Fr(12)), (Fr(7), Fr(24)), (Fr(9), Fr(40)),
                 (Fr(20), Fr(21)), (Fr(16), Fr(63)), (Fr(13), Fr(84)), (Fr(48), Fr(55))):
        xs = []
        for den in range(1, 41):
            for num in range(1, 60 * den + 1):
                x = Fr(num, den)
                if x.denominator != den:
                    continue
                if rat_sqrt(x * x + p * p) is not None and rat_sqrt(x * x + q * q) is not None:
                    xs.append(x)
        found[(p, q)] = xs
    best = max(found, key=lambda k: len(found[k]))
    p, q = best
    xs = found[best]
    print("        (p, q) = (%s, %s): abscissae %s" % (p, q, ", ".join(map(str, xs[:12]))))
    S = [(x, Fr(0)) for x in xs] + [(-x, Fr(0)) for x in xs] + \
        [(Fr(0), p), (Fr(0), -p), (Fr(0), q), (Fr(0), -q)]
    ok = all(rat_sqrt((P[0] - Q[0]) ** 2 + (P[1] - Q[1]) ** 2) is not None
             for P, Q in itertools.combinations(S, 2))
    check("a rational distance set with %d points on the line y = 0 and the 4 points "
          "(0, +-%s), (0, +-%s) off it" % (2 * len(xs), p, q), ok and len(xs) >= 2)
    # the curve of genus one for (p, q) = (7, 24): s^2 = xi^2 + 49 h^2, t^2 = xi^2 + 576 h^2 in P^3.
    # The pencil lambda*Q1 + mu*Q2 of diagonal quadrics has the diagonal
    # (lambda+mu, 49 lambda + 576 mu, -lambda, -mu); the base curve is smooth if the four members
    # with a vanishing diagonal entry are distinct points of the pencil.
    members = {(Fr(1), Fr(-1)), (Fr(576), Fr(-49)), (Fr(0), Fr(1)), (Fr(1), Fr(0))}
    distinct = len({(a / b if b != 0 else "inf") for a, b in members}) == 4
    proj = set()
    for xi in (Fr(0), Fr(693, 20), Fr(-693, 20), Fr(160, 33), Fr(-160, 33)):
        s_, t_ = rat_sqrt(xi * xi + 49), rat_sqrt(xi * xi + 576)
        if s_ is None or t_ is None:
            continue
        for e1 in (1, -1):
            for e2 in (1, -1):
                proj.add((xi, e1 * s_, e2 * t_, Fr(1)))
    for e1 in (1, -1):
        for e2 in (1, -1):
            proj.add((Fr(1), Fr(e1), Fr(e2), Fr(0)))          # points with h = 0
    on_curve = all(P[1] ** 2 == P[0] ** 2 + 49 * P[3] ** 2 and P[2] ** 2 == P[0] ** 2 + 576 * P[3] ** 2
                   for P in proj)
    check("the curve s^2 = xi^2 + 49, t^2 = xi^2 + 576: four distinct singular members of the "
          "pencil (smooth, genus one), and %d rational points with xi in {0, inf, +-693/20, "
          "+-160/33}; %d > 16" % (len(proj), len(proj)), distinct and on_curve and len(proj) == 24)
    return best, xs


# ---------------------------------------------------------------- [6]
def check_6():
    print("[6] Example 7.5 (a circle with its centre and two inverse points)")
    # unit circle, points e^{i theta} with u = tan(theta/4) rational; extra points 0, t, 1/t.
    # |e^{i theta} - t|^2 = 1 - 2 t cos(theta) + t^2 and |e^{i theta} - 1/t| = |e^{i theta} - t|/t.
    best = None
    for t in (Fr(2), Fr(3), Fr(3, 2), Fr(4), Fr(5, 2), Fr(4, 3), Fr(5), Fr(5, 3), Fr(7, 2),
              Fr(5, 4), Fr(7, 4), Fr(7, 3), Fr(8, 3), Fr(7, 5), Fr(9, 4)):
        us = []
        for den in range(1, 31):
            for num in range(1, 30 * den + 1):
                u = Fr(num, den)
                if u.denominator != den:
                    continue
                c2, s2 = (1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)   # cos, sin of theta/2
                cos_t = c2 * c2 - s2 * s2
                if rat_sqrt(1 - 2 * t * cos_t + t * t) is not None:
                    us.append(u)
        if best is None or len(us) > len(best[1]):
            best = (t, us)
    t, us = best
    print("        t = %s: tan(theta/4) = %s" % (t, ", ".join(map(str, us[:12]))))
    pts = []
    for u in us:
        c2, s2 = (1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)
        pt = (c2 * c2 - s2 * s2, 2 * s2 * c2)
        if pt not in pts:
            pts.append(pt)
    S = pts + [(Fr(0), Fr(0)), (t, Fr(0)), (1 / t, Fr(0))]
    on = all(x * x + y * y == 1 for x, y in pts)
    ok = all(rat_sqrt((P[0] - Q[0]) ** 2 + (P[1] - Q[1]) ** 2) is not None
             for P, Q in itertools.combinations(S, 2))
    check("a rational distance set with %d points on the unit circle and the 3 points 0, %s, %s "
          "off it" % (len(pts), t, 1 / t), on and ok and len(pts) >= 3)
    # the quartic of the note for t = 7/2:
    # (1+tau^2)^2 |e^{i theta} - t|^2 = (1-t)^2 (1+tau^2)^2 + 16 t tau^2,  theta = 4 arctan(tau)
    t0 = Fr(7, 2)
    ident = True
    rng = random.Random(7)
    for _ in range(200):
        tau = Fr(rng.randint(-40, 40), rng.randint(1, 40))
        c2, s2 = (1 - tau * tau) / (1 + tau * tau), 2 * tau / (1 + tau * tau)
        cos_t = c2 * c2 - s2 * s2
        lhs = (1 + tau * tau) ** 2 * (1 - 2 * t0 * cos_t + t0 * t0)
        rhs = (1 - t0) ** 2 * (1 + tau * tau) ** 2 + 16 * t0 * tau * tau
        ident = ident and lhs == rhs and 4 * rhs == 25 * tau ** 4 + 274 * tau ** 2 + 25
    check("(1+tau^2)^2 |e^{i theta} - 7/2|^2 = (25 tau^4 + 274 tau^2 + 25)/4 for theta = 4 arctan(tau), "
          "200 random rational tau", ident)
    # 25 v^2 + 274 v + 25 has two different non-zero roots, so the quartic in tau is squarefree
    squarefree = (274 * 274 - 4 * 25 * 25 != 0) and 25 != 0
    taus = [Fr(0)]
    for v in (Fr(1), Fr(2), Fr(5), Fr(33, 7), Fr(52, 25)):
        for w in {v, 1 / v}:
            taus += [w, -w]
    taus = sorted(set(taus))
    npts = 0
    good = True
    for tau in taus:
        y = rat_sqrt(25 * tau ** 4 + 274 * tau ** 2 + 25)
        good = good and y is not None and y != 0
        npts += 2
    check("Y^2 = 25 tau^4 + 274 tau^2 + 25 is squarefree (genus one) and has %d affine rational "
          "points with tau in +-{1, 2, 5, 1/2, 1/5, 33/7, 7/33, 52/25, 25/52} and tau = 0; %d > 16"
          % (npts, npts), squarefree and good and npts == 38)
    return t, us


# ---------------------------------------------------------------- [7]
def check_7():
    print("[7] numerical inequalities of Sections 4 and 5 (small cases; proved in Lean in general)")
    # crude bound: nine non-negative integers m_i <= d with sum >= 5d and sum m_i(m_i-1) <= 2(d-1)^2
    # force d <= 2.  Exhaustive for d <= 6 over multisets.
    bad = []
    for d in range(1, 7):
        for m in itertools.combinations_with_replacement(range(0, d + 1), 9):
            if sum(m) >= 5 * d and sum(x * (x - 1) for x in m) <= 2 * (d - 1) ** 2:
                if d > 2:
                    bad.append((d, m))
    check("nine multiplicities with sum >= 5d and sum m(m-1) <= 2(d-1)^2 exist only for d <= 2 "
          "(exhaustive, d <= 6, m_i <= d)", not bad)
    ex = [(d, m) for d in (1, 2) for m in itertools.combinations_with_replacement(range(0, d + 1), 9)
          if sum(m) >= 5 * d and sum(x * (x - 1) for x in m) <= 2 * (d - 1) ** 2]
    check("the crude bound alone does not exclude d = 2 (e.g. multiplicities %s)" %
          (next(m for d, m in ex if d == 2),), any(d == 2 for d, m in ex))
    ok = all((2 + 2 * g) + s + (1 - g) < 9 for g in (0, 1) for s in range(0, 5) if 4 * g + s <= 4)
    check("fibre count for degree two: (2+2g) + s + (1-g) < 9 whenever 4g + s <= 4", ok)
    ok = True
    for n in range(8, 40):
        for g in (0, 1):
            for s in range(0, 5):
                if 4 * g + s <= 4:
                    for d in range(1, 50):
                        if Fr((n + 1) * d, 2) - s <= 4 * d - 4 + 4 * g:
                            ok = False
    check("collinear anchors: (n+1)d/2 - s <= 4d - 4 + 4g has no solution with n >= 8, d >= 1, "
          "4g+s <= 4", ok)
    # case distinction in the proof of Proposition 5.2: a branch of multiplicity m and class c;
    # k = number of the lines L_i through its centre (0, 1 or 2); tang = one of them is the tangent.
    # weight w = 2(m-1) + (c if tang else 0); intersection numbers m (not tangent), m+c (tangent).
    # Claim: w >= (sum of intersection numbers)/2 if all of them are even, and
    #        w >= (sum of intersection numbers)/2 - 1 in any case.
    ok = True
    for m in range(1, 25):
        for c in range(1, 25):
            for k in (0, 1, 2):
                for tang in ((False,) if k == 0 else (False, True)):
                    iota = [m + c] + [m] * (k - 1) if tang else [m] * k
                    w = 2 * (m - 1) + (c if tang else 0)
                    if all(i % 2 == 0 for i in iota):
                        ok &= (2 * w >= sum(iota))
                    ok &= (2 * w >= sum(iota) - 2)
    check("weights in the proof of Proposition 5.2: w >= (sum iota)/2 for even intersection "
          "numbers and w >= (sum iota)/2 - 1 always (m, c <= 24)", ok)
    # Remark 5.4: seven anchors (alpha, 0) and the line u = 36.  The function of the anchor alpha
    # is l_alpha = u - 2 alpha x + alpha^2 = (36 + alpha^2) - 2 alpha x on that line; as a
    # polynomial in x it is the pair (constant term, coefficient of x).
    def ell(alpha):
        return (Fr(36 + alpha * alpha), Fr(-2 * alpha))
    anchors = [0, 1, 36, 2, 18, 3, 12]
    ok = (len(set(anchors)) == 7 and ell(0) == (Fr(36), Fr(0)))
    for al in (1, 2, 3):
        f = Fr(6, al) ** 2
        ok &= (Fr(36, al) in anchors and ell(Fr(36, al)) == (f * ell(al)[0], f * ell(al)[1]))
    zeros = [-ell(al)[0] / ell(al)[1] for al in (1, 2, 3)]
    ok &= (len(set(zeros)) == 3)
    # three independent square roots, odd order at the three zeros and at infinity:
    # 2g - 2 = 2^3 (0 - 2) + 2^2 * 4 = 0
    ok &= (2 ** 3 * (-2) + 2 ** 2 * (len(zeros) + 1) == 0)
    check("Remark 5.4: on the line u = 36 the functions of the anchors 36, 18, 12 are (6/alpha)^2 "
          "times those of 1, 2, 3, that of 0 is 36; three distinct zeros %s; genus one"
          % [str(z) for z in zeros], ok)


# ---------------------------------------------------------------- [8]
def check_8():
    print("[8] at most two lines through four of eight points, at most two circles through five")
    # three sets of size >= 4 in an 8-set with pairwise intersections of size <= 1 do not exist;
    # three sets of size >= 5 with pairwise intersections of size <= 2 do not exist.
    # (supersets only make intersections larger, so sizes exactly 4 resp. 5 suffice)
    def exists(size, inter):
        sets = [frozenset(c) for c in itertools.combinations(range(8), size)]
        first = sets[0]                       # by symmetry
        for s2 in sets:
            if len(first & s2) > inter:
                continue
            for s3 in sets:
                if len(first & s3) <= inter and len(s2 & s3) <= inter:
                    return True
        return False
    check("no three 4-subsets of an 8-set with pairwise intersections of size <= 1", not exists(4, 1))
    check("no three 5-subsets of an 8-set with pairwise intersections of size <= 2", not exists(5, 2))


# ---------------------------------------------------------------- [9]
def pmul(a, b):
    """product of two polynomials given as dicts {exponent tuple: integer coefficient}"""
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = tuple(i + j for i, j in zip(ea, eb))
            out[e] = out.get(e, 0) + ca * cb
    return {e: c for e, c in out.items() if c != 0}


def padd(a, b, sign=1):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, 0) + sign * c
    return {e: c for e, c in out.items() if c != 0}


def peval(a, vals):
    tot = Fr(0)
    for e, c in a.items():
        term = Fr(c)
        for v, k in zip(vals, e):
            term *= Fr(v) ** k
        tot += term
    return tot


def check_9():
    print("[9] Section 10: the size condition for the coordinates r_i (Proposition 10.2)")
    rng = random.Random(20261208)
    random.seed(9)
    # variables (S, t1, t2); H = q^2 S^2 - (q t1 - p)^2 - (q t2 - p')^2
    ok_sum = ok_zero = ok_deg = True
    worst = 0
    for _ in range(300):
        q = rng.randint(1, 40)
        p = rng.randint(-60, 60)
        pp = rng.randint(-60, 60)
        S2 = {(2, 0, 0): q * q}
        l1 = {(0, 1, 0): q, (0, 0, 0): -p}
        l2 = {(0, 0, 1): q, (0, 0, 0): -pp}
        l1 = {e: c for e, c in l1.items() if c != 0}
        l2 = {e: c for e, c in l2.items() if c != 0}
        H = padd(padd(S2, pmul(l1, l1), -1), pmul(l2, l2), -1)
        s_i = q * q + (q + abs(p)) ** 2 + (q + abs(pp)) ** 2
        norm = sum(abs(c) for c in H.values())
        ok_sum &= (norm == s_i) and len(H) > 0
        ok_deg &= max(sum(e) for e in H) == 2
        worst = max(worst, s_i)
        # H vanishes at (r, x, y) whenever r^2 = (x - p/q)^2 + (y - p'/q)^2: check the identity
        # H(S, x, y) = q^2 (S^2 - f(x, y)) at random rational arguments
        for _ in range(5):
            S, x, y = rnd(), rnd(), rnd()
            f = (x - Fr(p, q)) ** 2 + (y - Fr(pp, q)) ** 2
            ok_zero &= peval(H, (S, x, y)) == q * q * (S * S - f)
    check("||H|| = q^2 + (q+|p|)^2 + (q+|p'|)^2 for 300 random anchors (p/q, p'/q)", ok_sum,
          "(largest value %d)" % worst)
    check("H is non-zero of total degree two", ok_deg)
    check("H(S, x, y) = q^2 (S^2 - (x-p/q)^2 - (y-p'/q)^2) at random rational arguments", ok_zero)

    # dz ^ dw = -2i dx ^ dy for z = x + iy, w = x - iy: the Jacobian determinant of (z, w)
    # with respect to (x, y) is  1 * (-i) - i * 1 = -2i
    jac = GQ(1, 0) * GQ(0, -1) - GQ(0, 1) * GQ(1, 0)
    check("Jacobian determinant of (z, w) = (x+iy, x-iy) is -2i", jac == GQ(0, -2))

# ---------------------------------------------------------------- [10]
def _line_through(P, Q):
    """normalised equation (0, c1, c2, c0) of the line through two different points"""
    c1, c2 = P[1] - Q[1], Q[0] - P[0]
    c0 = -(c1 * P[0] + c2 * P[1])
    lead = c1 if c1 != 0 else c2
    return (Fr(0), Fr(c1) / lead, Fr(c2) / lead, Fr(c0) / lead)


def _circle_through(P, Q, R):
    """normalised equation (1, c1, c2, c0) of the circle through three points, or None if they
    are collinear"""
    (x1, y1), (x2, y2), (x3, y3) = P, Q, R
    det = (x1 - x2) * (y1 - y3) - (x1 - x3) * (y1 - y2)
    if det == 0:
        return None
    n1, n2, n3 = x1 * x1 + y1 * y1, x2 * x2 + y2 * y2, x3 * x3 + y3 * y3
    # c1 (x1-x2) + c2 (y1-y2) = -(n1-n2),  c1 (x1-x3) + c2 (y1-y3) = -(n1-n3)
    r1, r2 = -(n1 - n2), -(n1 - n3)
    c1 = Fr(r1 * (y1 - y3) - r2 * (y1 - y2), det)
    c2 = Fr((x1 - x2) * r2 - (x1 - x3) * r1, det)
    c0 = -(n1 + c1 * x1 + c2 * y1)
    return (Fr(1), c1, c2, c0)


def _on(curve, P):
    c3, c1, c2, c0 = curve
    return c3 * (P[0] * P[0] + P[1] * P[1]) + c1 * P[0] + c2 * P[1] + c0 == 0


def _sigma(curve, P):
    """reflection in the line, respectively inversion in the circle (None at the centre)"""
    c3, c1, c2, c0 = curve
    if c3 == 0:
        t = 2 * (c1 * P[0] + c2 * P[1] + c0) / (c1 * c1 + c2 * c2)
        return (P[0] - t * c1, P[1] - t * c2)
    cx, cy = -c1 / 2, -c2 / 2
    rho2 = cx * cx + cy * cy - c0
    dx, dy = P[0] - cx, P[1] - cy
    n = dx * dx + dy * dy
    if n == 0:
        return None
    return (cx + rho2 * dx / n, cy + rho2 * dy / n)


def is_adapted(curve, A):
    """Definition 1.1 of the note"""
    c3, c1, c2, c0 = curve
    pairs = set()
    for P in A:
        if _on(curve, P):
            continue
        S = _sigma(curve, P)
        if S is None:                 # the centre of the circle
            continue
        pairs.add(frozenset((P, S)))
    return len(pairs) <= (2 if c3 == 0 else 1)


def adapted_curves(A):
    """G(A) for a set A of at least eight points, by enumeration: a line of G(A) contains at
    least |A| - 4 >= 2 points of A and a circle at least |A| - 3 >= 3."""
    A = [(Fr(x), Fr(y)) for (x, y) in A]
    assert len(set(A)) == len(A) >= 8
    cands = set()
    for P, Q in itertools.combinations(A, 2):
        cands.add(_line_through(P, Q))
    for P, Q, R in itertools.combinations(A, 3):
        c = _circle_through(P, Q, R)
        if c is not None:
            cands.add(c)
    return {c for c in cands if is_adapted(c, A)}, A


def lemma_6_1_holds(A):
    """the assertions of Lemma 6.1 for the set A; returns (ok, |G(A)|)"""
    G, A = adapted_curves(A)
    lines = [c for c in G if c[0] == 0]
    circles = [c for c in G if c[0] != 0]
    ok = len(G) <= 2 and len(circles) <= 1
    if len(lines) == 2:
        (_, a1, b1, _), (_, a2, b2, _) = lines
        ok = ok and a1 * a2 + b1 * b2 == 0 and not circles
        ok = ok and all(_on(lines[0], P) or _on(lines[1], P) for P in A)
    if len(lines) > 2:
        ok = False
    return ok, len(G)


def check_10():
    print("[10] Lemma 6.1 (revision 3): G(A) has at most two elements if |A| >= 8")
    h = Fr(1, 2)
    p, q = (Fr(3, 5), Fr(4, 5)), (Fr(5, 13), Fr(12, 13))
    ex1 = [p, (p[0], -p[1]), q, (q[0], -q[1]), (1, 0), (0, 0), (2, 0), (h, 0)]
    G1, _ = adapted_curves(ex1)
    check("Remark 6.2, first example {p, conj p, q, conj q, 1, 0, 2, 1/2}: G(A) = {real axis, "
          "unit circle}", G1 == {(0, 0, 1, 0), (1, 0, 0, -1)})
    ex2 = [(1, 0), (-1, 0), (2, 0), (-2, 0), (0, 1), (0, -1), (0, 2), (0, -2)]
    G2, _ = adapted_curves(ex2)
    check("Remark 6.2, second example {+-1, +-2, +-i, +-2i}: G(A) = {the two coordinate axes}",
          G2 == {(0, 0, 1, 0), (0, 1, 0, 0)})
    # all 8-point subsets of the 13 lattice points with |x| + |y| <= 2
    pts = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x) + abs(y) <= 2]
    assert len(pts) == 13
    good, hist, total = True, {}, 0
    for A in itertools.combinations(pts, 8):
        ok, g = lemma_6_1_holds(A)
        good &= ok
        hist[g] = hist.get(g, 0) + 1
        total += 1
    check("all %d subsets of eight of the 13 lattice points with |x|+|y| <= 2: the assertions of "
          "Lemma 6.1 hold" % total, good,
          "(|G(A)| = 0, 1, 2 for %d, %d, %d subsets)" % (hist.get(0, 0), hist.get(1, 0), hist.get(2, 0)))
    # families built to be adapted to two curves
    random.seed(10)
    good, n2, tot = True, 0, 0
    unit = [(Fr(1 - t * t, 1 + t * t), Fr(2 * t, 1 + t * t)) for t in
            (Fr(1, 2), Fr(1, 3), Fr(2, 3), Fr(1, 4), Fr(3, 4), Fr(1, 5), Fr(2, 5))]
    for _ in range(150):
        kind = random.randint(0, 2)
        if kind == 0:      # a line with two mirror pairs and a circle with centre and inverse pair
            a, b = random.sample(unit, 2)
            t = Fr(random.randint(2, 9), random.randint(1, 5))
            if t == 1:
                continue
            A = {a, (a[0], -a[1]), b, (b[0], -b[1]), (Fr(1), Fr(0)), (Fr(-1), Fr(0)),
                 (Fr(0), Fr(0)), (t, Fr(0)), (1 / t, Fr(0))}
        elif kind == 1:    # two perpendicular lines
            xs = random.sample(range(1, 9), 2)
            ys = random.sample(range(1, 9), 2)
            A = {(Fr(s * x), Fr(0)) for x in xs for s in (1, -1)} | \
                {(Fr(0), Fr(s * y)) for y in ys for s in (1, -1)}
            if random.random() < 0.5:
                A.add((Fr(0), Fr(0)))
        else:              # points of the unit circle, the centre, an inverse pair, extra points
            A = set(random.sample(unit, 5)) | {(Fr(0), Fr(0)), (Fr(3), Fr(0)), (Fr(1, 3), Fr(0))}
            if random.random() < 0.5:
                A.add((Fr(-1), Fr(0)))
        if len(A) < 8:
            continue
        ok, g = lemma_6_1_holds(sorted(A))
        good &= ok
        n2 += (g == 2)
        tot += 1
    check("%d sets built to be adapted to a line and a circle, to two perpendicular lines, or to "
          "a circle: the assertions of Lemma 6.1 hold" % tot, good,
          "(|G(A)| = 2 in %d cases)" % n2)



def main():
    check_1()
    check_2()
    check_3()
    check_4()
    check_5()
    check_6()
    check_7()
    check_8()
    check_9()
    check_10()
    print("%d checks, %d failed" % (OK + FAIL, FAIL))
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
