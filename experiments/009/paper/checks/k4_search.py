"""Edge-difference ratios of the U_{2}-realizations of G_4 = K_{2,3}.

Standard library only. Run from paper/: python3 -I -B checks/k4_search.py

G_4 is K_{2,3} with parts {o, l} and {a_1, a_2, r} (Proposition 3.7(ii)).
A U_{2}-realization f is injective, and each of its six edge differences is
+-2^e for an integer e. Translations and multiplication by +-2^t do not change
the ratios of edge differences, so we may assume f(o) = 0 and that the
smallest exponent is 0. Remark 8.1 gives alpha = 2^(k-2) = 4 for k = 4, and
Theorem 1.2(b) then bounds every ratio by (4 alpha)^M = 16^6 = 2^24, so all
exponents lie in [0, 24]. The search below runs through all realizations
with exponents in [0, E], E = 24, and reports the largest height of a ratio
of two edge differences, that is, 2 to the power of the largest difference
of two exponents.
"""
import itertools
from collections import defaultdict

E = 24


def main():
    # f(o) = 0 and f(l) = d. A vertex w of the other part has f(w) = x with
    # x = s * 2^p (edge o-w) and x - d = t * 2^q (edge l-w).
    cand = defaultdict(dict)
    for s, p, t, q in itertools.product((1, -1), range(E + 1), (1, -1), range(E + 1)):
        x = s * 2 ** p
        d = x - t * 2 ** q
        if d != 0:
            cand[d][x] = (p, q)
    best, example, count = -1, None, 0
    for d, xs in cand.items():
        for triple in itertools.combinations(sorted(xs), 3):
            exps = [e for x in triple for e in xs[x]]
            if min(exps) != 0:
                continue  # counted once, at the scale with smallest exponent 0
            count += 1
            spread = max(exps) - min(exps)
            if spread > best:
                best, example = spread, (d, triple)
    d, triple = example
    print(f'realizations of K_2,3 with f(o) = 0, exponents in [0, {E}] and smallest exponent 0: {count}')
    print(f'largest height of a ratio of edge differences: 2^{best} = {2 ** best}')
    print(f'example: f(o) = 0, f(l) = {d}, other part {list(triple)}')


if __name__ == '__main__':
    main()
