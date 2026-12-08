#!/usr/bin/env python3
"""
test_tools.py -- self-tests of the exact tools in common.py on polynomials with
KNOWN root structure, plus a randomized cross-check Sturm vs Bernstein vs
explicit roots.  (Guards against a bug in my own verification machinery.)
"""
import random
from fractions import Fraction as Fr
from common import (pmul, padd, psub, peval, pderiv, ptrim, pdivmod, pgcd, squarefree_part,
                    sturm_chain, variations, sturm_positive_on, bernstein_positive_on,
                    isolate_real_roots, refine_root, cauchy_bound, bernstein_coeffs,
                    compose_affine)


def from_roots(roots, lead=1):
    p = [lead]
    for r in roots:
        r = Fr(r)
        p = pmul(p, [-r.numerator, r.denominator])
    return p


def main():
    random.seed(20261208)
    # 1. Sturm counts on (x-1)(x-2)(x-3)
    p = from_roots([1, 2, 3])
    ch = sturm_chain(p)
    assert variations(ch, 0) - variations(ch, 4) == 3
    assert variations(ch, Fr(3, 2)) - variations(ch, Fr(5, 2)) == 1
    assert variations(ch, 1) - variations(ch, 2) == 1      # (1,2]: root 2 counted, root 1 not
    assert variations(ch, 1) - variations(ch, Fr(3, 2)) == 0
    print("1. Sturm counts on (x-1)(x-2)(x-3): ok")

    # 2. non-squarefree polynomial (x-1)^2 (x+2)
    p = pmul(from_roots([1, 1]), from_roots([-2]))
    assert sturm_positive_on(p, 2, 3)[0] is True
    assert sturm_positive_on(p, -1, Fr(1, 2))[0] is True
    assert sturm_positive_on(p, 0, 2)[0] is False           # double root at 1 inside
    assert sturm_positive_on(p, -3, 0)[0] is False          # negative at -3
    assert bernstein_positive_on(p, 2, 3)[0] is True
    assert bernstein_positive_on(p, -1, Fr(1, 2))[0] is True
    assert bernstein_positive_on(p, 0, 2, maxdepth=30)[0] is False
    assert squarefree_part(p) in ([-2, 1, 1], [2, -1, -1])
    print("2. non-squarefree handling: ok")

    # 3. no real roots
    assert isolate_real_roots([1, 0, 1])[0] == []
    assert sturm_positive_on([1, 0, 1], -100, 100)[0] is True
    print("3. x^2+1: ok")

    # 4. Bernstein needs subdivision / must fail
    p = padd(pmul([Fr(-1, 2), 1], [Fr(-1, 2), 1]), [Fr(1, 1000)])
    b0 = bernstein_coeffs(compose_affine(p, Fr(0), Fr(1)), 2)
    assert b0[1] < 0                                        # depth-0 certificate fails ...
    ok, pieces, depth = bernstein_positive_on(p, 0, 1)
    assert ok and pieces > 1                                # ... but subdivision succeeds
    assert bernstein_positive_on(pmul([Fr(-1, 2), 1], [Fr(-1, 2), 1]), 0, 1, maxdepth=25)[0] is False
    assert bernstein_positive_on([-2, 0, 1], 0, 2, maxdepth=25)[0] is False
    assert bernstein_positive_on([-2, 0, 1], Fr(3, 2), 3)[0] is True
    print("4. Bernstein subdivision behaviour: ok (pieces=%d, depth=%d on the near-zero example)" % (pieces, depth))

    # 5. root isolation and refinement
    iv, ch = isolate_real_roots([-2, 0, 1])
    assert len(iv) == 2
    lo, hi = refine_root(ch, iv[1][0], iv[1][1], Fr(1, 10 ** 30))
    assert lo * lo < 2 <= hi * hi and hi - lo <= Fr(1, 10 ** 30)
    w = from_roots(range(1, 11))
    iv, ch = isolate_real_roots(w)
    assert len(iv) == 10
    for k, (lo, hi) in enumerate(iv, start=1):
        assert lo < k <= hi
    print("5. isolation of sqrt(2) and of the roots 1..10 of the Wilkinson-10 polynomial: ok")

    # 6. randomized cross-check: polynomials with known rational roots (+ a positive quadratic factor)
    trials = 0
    agree = 0
    for _ in range(600):
        k = random.randint(0, 5)
        roots = [Fr(random.randint(-40, 40), random.randint(1, 9)) for _ in range(k)]
        p = from_roots(roots, lead=random.choice([1, 2, 3, 7]))
        if random.random() < 0.5:
            c = random.randint(1, 5)
            p = pmul(p, [c, random.randint(-2, 2), 1 + random.randint(1, 3) ** 2 * 1])  # may or may not have real roots
        if random.random() < 0.5:
            p = [-c for c in p]
        a = Fr(random.randint(-50, 50), random.randint(1, 7))
        b = a + Fr(random.randint(1, 60), random.randint(1, 7))
        okS, _ = sturm_positive_on(p, a, b)
        okB, _, _ = bernstein_positive_on(p, a, b, maxdepth=45)
        # independent truth straight from the CONSTRUCTED roots (the optional quadratic factor
        # c + r x + (1+k^2) x^2 has discriminant r^2 - 4c(1+k^2) <= 4 - 8 < 0, so no real roots)
        has_root = any(a <= r <= b for r in roots)
        truth = (not has_root) and peval(p, a) > 0
        trials += 1
        assert okS == truth, (p, a, b, okS, truth)
        assert okB == truth, (p, a, b, okB, truth)
        agree += 1
        # the isolation routine must see the same number of distinct real roots
        iv, ch = isolate_real_roots(p)
        assert len(iv) == len(set(roots)), (p, iv, roots)
    print("6. randomized cross-check Sturm == Bernstein == truth from constructed roots on %d random cases: ok" % trials)

    # 7. root isolation finds exactly the constructed distinct roots
    for _ in range(200):
        k = random.randint(1, 6)
        roots = sorted({Fr(random.randint(-30, 30), random.randint(1, 6)) for _ in range(k)})
        mult = [random.randint(1, 3) for _ in roots]
        p = [random.choice([-3, -1, 1, 2])]
        for r, m in zip(roots, mult):
            for _ in range(m):
                p = pmul(p, [-r.numerator, r.denominator])
        iv, ch = isolate_real_roots(p)
        assert len(iv) == len(roots)
        for (lo, hi), r in zip(iv, roots):
            assert lo < r <= hi
            lo2, hi2 = refine_root(ch, lo, hi, Fr(1, 10 ** 12))
            assert lo2 < r <= hi2
    print("7. isolation recovers constructed rational roots with multiplicities 1..3 (200 cases): ok")

    # 8. pdivmod / pgcd identities
    for _ in range(200):
        p = [random.randint(-9, 9) for _ in range(random.randint(1, 8))] + [random.randint(1, 9)]
        q = [random.randint(-9, 9) for _ in range(random.randint(0, 4))] + [random.randint(1, 9)]
        quo, rem = pdivmod(p, q)
        assert padd(pmul(quo, q), rem) == [Fr(c) for c in ptrim(p)]
        assert len(rem) < len(q)
        g = pgcd(pmul(p, q), pmul(q, q))
        assert len(g) >= len(ptrim(q))
    print("8. division/gcd identities: ok")
    print("ALL TOOL SELF-TESTS PASSED")


if __name__ == "__main__":
    main()
