#!/usr/bin/env python3
"""
seven_anchors.py -- exact checks for Section 4.1 of the note (seven anchors, added in revision 3).
Python standard library only (fractions, integers).  Nothing is floating point.

  [1] Proposition 4.8(i),(ii), numerical part: all integer data allowed by Lemma 4.1(i)
      (4 g_C + |Sigma| <= 4) and the inequalities of Lemmas 4.3 and 4.4 for n = 7, that is
          s = sum mu_i >= 4 d_z + eps,  s >= 4 d_w + eps,  sum mu_i (mu_i - 1) <= 2 (d_z - 1)(d_w - 1) - 2 g_C,
      with eps = 4 - 4 g_C - |Sigma| and eight indices (seven anchors and infinity), are
      enumerated for d_z, d_w <= DMAX (default 12).  Checked: if max(d_z, d_w) >= 3 then
      d_z = d_w = d, eps = 0, s = 4 d, and the multiplicities are of the types listed in
      Proposition 4.8(ii); every listed type occurs.  The data with max(d_z, d_w) <= 2 that pass
      the inequalities are printed: bidegrees (2, 1), (1, 2) and (2, 2) are excluded in the note
      by a count of fibres, not by these inequalities.  (The Lean module
      CrossDist/SevenAnchors.lean proves, from the fields of FibreData and the hypothesis
      4 g_C + |Sigma| <= 4, neither of which is derived in Lean, that the bidegree is (1, 1) or
      (d, d) with d >= 3, and for (d, d) with d >= 3 that eps = 0 and s = 4 d, with the
      multiplicities for odd d; the two types for even d are not formalised (row 3 of Table 2
      of the note).  This program checks the arithmetic only for d_z, d_w <= DMAX.)
  [2] The example after Lemma 4.9: phi(t) = t + A/(t - i) + B/(t - i)^2 with A = -12 - 4 sqrt3,
      B = -(16 + 8 sqrt3) i.  Exact arithmetic in Q(r)(i), r^4 = 12 (r = sqrt(2 sqrt3),
      sqrt3 = r^2 / 2).  Checked: the three roots v of v^3 - A v - 2 B are (2 + 2 sqrt3) i and
      -(1 + sqrt3) i +- r; with xi = -B / v^2 the points Q = i + xi are 0 and -+(1 + sqrt3) r / 2,
      which are real; the fibre through -i is -i + N + N' with N, N' = +-(2 + sqrt3).
      The identities that make these computations a proof of the fibre structure are the Lean
      theorems Cubic.crit_fibre and Cubic.cubic_lemma (CrossDist/CubicLemma.lean).

Usage: python3 seven_anchors.py [DMAX]
"""
import sys
from fractions import Fraction as Fr
from math import isqrt

OK = 0
FAIL = 0


def check(cond, msg):
    global OK, FAIL
    if cond:
        OK += 1
    else:
        FAIL += 1
        print('FAIL:', msg)


# ------------------------------------------------------------------------------------- [1]
def bounded_partitions(total, parts, maxpart, budget):
    """Non-increasing tuples of `parts` integers >= 0 with the given sum, entries <= maxpart,
    and sum m (m - 1) <= budget."""
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(min(total, maxpart), -1, -1):
        if first * parts < total:
            break
        cost = first * (first - 1)
        if cost > budget:
            continue
        for rest in bounded_partitions(total - first, parts - 1, first, budget - cost):
            yield (first,) + rest


def listed_types(d):
    """The multiplicity types of Proposition 4.8(ii) for bidegree (d, d), d >= 3, as a set of
    (g_C, |Sigma|, sorted mu)."""
    out = set()
    if d % 2 == 1:
        k = (d - 1) // 2
        out.add((0, 4, tuple([k + 1] * 4 + [k] * 4)))
    else:
        k = d // 2
        out.add((0, 4, tuple([k] * 8)))
        out.add((1, 0, tuple([k] * 8)))
        out.add((0, 4, tuple([k + 1] + [k] * 6 + [k - 1])))
    return out


def part1(dmax):
    print('[1] Proposition 4.8(i),(ii): exhaustive check of the inequalities for d_z, d_w <= %d'
          % dmax)
    small = []
    found = {}
    for dz in range(1, dmax + 1):
        for dw in range(1, dmax + 1):
            pa = (dz - 1) * (dw - 1)
            for g in (0, 1):
                if g > pa:
                    continue
                for sig in range(0, 5 - 4 * g):
                    eps = 4 - 4 * g - sig
                    budget = 2 * pa - 2 * g
                    if budget < 0:
                        continue
                    need = 4 * max(dz, dw) + eps
                    # sum mu(mu-1) >= s^2/8 - s, so s^2 - 8 s - 8 budget <= 0
                    smax = 4 + isqrt(16 + 8 * budget)
                    for s in range(need, smax + 1):
                        for mu in bounded_partitions(s, 8, s, budget):
                            if max(dz, dw) <= 2:
                                small.append((dz, dw, g, sig, mu))
                                continue
                            ok = (dz == dw and eps == 0 and s == 4 * dz
                                  and (g, sig, mu) in listed_types(dz))
                            check(ok, 'unexpected data d=(%d,%d) g=%d |Sigma|=%d mu=%s'
                                  % (dz, dw, g, sig, mu))
                            if dz == dw:
                                found.setdefault(dz, set()).add((g, sig, mu))
    for d in range(3, dmax + 1):
        check(found.get(d, set()) == listed_types(d),
              'the listed types for d=%d do not all occur: %s' % (d, found.get(d)))
    print('    every datum with max(d_z, d_w) >= 3 is of a type of Proposition 4.8(ii), and every')
    print('    such type occurs (d = 3..%d)' % dmax)
    print('    data with max(d_z, d_w) <= 2 that satisfy the inequalities (excluded in the note')
    print('    for (2,1), (1,2), (2,2) by the count of fibres in the proof of Proposition 4.8(i)):')
    seen = set()
    for dz, dw, g, sig, mu in small:
        key = (dz, dw)
        if (dz, dw) == (1, 1) or key in seen:
            continue
        seen.add(key)
        ex = [m for m in small if m[0] == dz and m[1] == dw]
        print('      bidegree (%d,%d): %d data, e.g. g=%d |Sigma|=%d mu=%s'
              % (dz, dw, len(ex), ex[0][2], ex[0][3], ex[0][4]))
    check({(m[0], m[1]) for m in small} == {(1, 1), (1, 2), (2, 1), (2, 2)},
          'unexpected small bidegrees')


# ------------------------------------------------------------------------------------- [2]
# Q(r) with r^4 = 12: elements are 4-tuples of Fractions (coefficients of 1, r, r^2, r^3).
def qadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qneg(a):
    return tuple(-x for x in a)


def qmul(a, b):
    c = [Fr(0)] * 7
    for i in range(4):
        for j in range(4):
            c[i + j] += a[i] * b[j]
    # r^4 = 12, r^5 = 12 r, r^6 = 12 r^2
    return (c[0] + 12 * c[4], c[1] + 12 * c[5], c[2] + 12 * c[6], c[3])


def q(c0=0, c1=0, c2=0, c3=0):
    return (Fr(c0), Fr(c1), Fr(c2), Fr(c3))


ZERO = q()
SQRT3 = q(0, 0, Fr(1, 2), 0)      # sqrt3 = r^2 / 2
R = q(0, 1, 0, 0)


# complex numbers over Q(r): pairs (re, im)
def cadd(a, b):
    return (qadd(a[0], b[0]), qadd(a[1], b[1]))


def cneg(a):
    return (qneg(a[0]), qneg(a[1]))


def csub(a, b):
    return cadd(a, cneg(b))


def cmul(a, b):
    return (qadd(qmul(a[0], b[0]), qneg(qmul(a[1], b[1]))),
            qadd(qmul(a[0], b[1]), qmul(a[1], b[0])))


def cq(x):
    return (x, ZERO)


def iq(x):
    return (ZERO, x)


CZERO = (ZERO, ZERO)
I = (ZERO, q(1))


def part2():
    print('[2] the example after Lemma 4.9, exact arithmetic in Q(r)(i), r^4 = 12')
    one = q(1)
    A = cq(qadd(q(-12), qmul(q(-4), SQRT3)))                 # -12 - 4 sqrt3
    B = iq(qneg(qadd(q(16), qmul(q(8), SQRT3))))             # -(16 + 8 sqrt3) i
    s1 = qadd(one, SQRT3)                                      # 1 + sqrt3
    v0 = iq(qmul(q(2), s1))                                    # (2 + 2 sqrt3) i
    vp = cadd(iq(qneg(s1)), cq(R))                             # -(1 + sqrt3) i + r
    vm = cadd(iq(qneg(s1)), cq(qneg(R)))                       # -(1 + sqrt3) i - r
    # the three roots of v^3 - A v - 2 B
    for v in (v0, vp, vm):
        val = csub(csub(cmul(cmul(v, v), v), cmul(A, v)), cmul(cq(q(2)), B))
        check(val == CZERO, 'v is not a root of v^3 - A v - 2B')
    check(cadd(cadd(v0, vp), vm) == CZERO, 'roots do not add up to 0')
    check(cmul(cmul(v0, vp), vm) == cmul(cq(q(2)), B), 'product of roots is not 2B')
    check(len({v0, vp, vm}) == 3, 'roots not distinct')
    # Q = i + xi with xi v^2 = -B; claimed Q: 0, -(1+sqrt3) r / 2, +(1+sqrt3) r / 2
    half = q(Fr(1, 2))
    claims = [(v0, ZERO), (vp, qneg(qmul(half, qmul(s1, R)))), (vm, qmul(half, qmul(s1, R)))]
    for v, Qre in claims:
        xi = csub(cq(Qre), I)                                  # Q - i, with Q real
        check(cadd(cmul(xi, cmul(v, v)), B) == CZERO, 'xi v^2 != -B')
    # fibre through -i: c = phi(-i) = -i + i A / 2 - B / 4; quadratic factor
    # v^2 - (c + i) v - i B / 2 with roots N - i, N = +-(2 + sqrt3)
    c = cadd(cadd(cneg(I), cmul(I, cmul(cq(half), A))), cmul(cq(q(Fr(-1, 4))), B))
    check(c == iq(q(-3)), 'c != -3i')
    for sign in (1, -1):
        N = cq(qmul(q(sign), qadd(q(2), SQRT3)))
        x = csub(N, I)
        val = csub(csub(cmul(x, x), cmul(cadd(c, I), x)), cmul(I, cmul(cq(half), B)))
        check(val == CZERO, 'N = %+d (2 + sqrt3) is not in the fibre through -i' % sign)
    print('    ramification points i, (3 + 2 sqrt3) i, +-r - sqrt3 i; points Q: oo, 0, -+(1 + sqrt3) r/2')
    print('    (all real); fibre through -i: -i + (2 + sqrt3) - (2 + sqrt3); c = -3 i')


if __name__ == '__main__':
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    part1(dmax)
    part2()
    print('checks passed: %d, failed: %d' % (OK, FAIL))
    sys.exit(1 if FAIL else 0)
