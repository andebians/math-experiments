#!/usr/bin/env python3
"""
heuristic_density.py -- FLOATING-POINT EXPLORATION ONLY (nothing here is a proof).

Plausibility check of the member counts found by family_survey.py against the
Hardy-Littlewood / Bateman-Horn (Green-Tao-Ziegler) prediction
      #{members with s <= X}  ~  S * I(X),
      S    = prod_p beta_p,  beta_p = (#admissible residue pairs mod p)/p^2 * (1-1/p)^(-9),
      I(X) = int_{s=1}^{X} int_{u=-4.94 s}^{0.96 s}  ds du / prod_i log L_i(s,u).
A search that silently lost members would show up as a deficit against this.
"""
import math
from common import FORMS
from boxes import primes_upto


def lines_mod_p(p):
    L = set()
    for a, b in FORMS:
        if b % p == 0:
            L.add("inf")
        else:
            L.add((-a * pow(b, -1, p)) % p)
    return len(L)


def singular_series(pmax):
    S = 1.0
    for p in primes_upto(pmax):
        adm = (p - 1) * (p + 1 - lines_mod_p(p))        # admissible residue pairs
        S *= adm / (p * p) * (1 - 1 / p) ** (-9)
    return S


def integral(X, ns=4000, nt=400):
    lo, hi = -4.94, 0.96
    tot = 0.0
    # substitution s = exp(x): ds = s dx ; integrand s * int dt / prod log(s l_i(t))  -> s^2 dx
    x0, x1 = math.log(12.0), math.log(X)        # start at s = 12 (below that the integrand is negligible)
    hx = (x1 - x0) / ns
    ht = (hi - lo) / nt
    ell = [[a + b * (lo + (j + 0.5) * ht) for (a, b) in FORMS] for j in range(nt)]
    logell = [[math.log(v) for v in row] for row in ell]
    for i in range(ns):
        x = x0 + (i + 0.5) * hx
        s = math.exp(x)
        inner = 0.0
        for row in logell:
            pr = 1.0
            for lv in row:
                pr *= (x + lv)
            inner += 1.0 / pr
        tot += s * s * inner * ht * hx
    return tot


def main():
    print("[FLOAT EXPLORATION -- not a proof]")
    S = singular_series(10 ** 6)
    print("singular series S (primes up to 10^6) ~ %.2f" % S)
    for p in (2, 3, 5, 7, 11, 13):
        adm = (p - 1) * (p + 1 - lines_mod_p(p))
        print("   p=%2d: distinct zero lines %d, admissible pairs %d of %d, beta_p = %.4f"
              % (p, lines_mod_p(p), adm, p * p, adm / (p * p) * (1 - 1 / p) ** (-9)))
    observed = {10 ** 3: 2, 10 ** 4: 25, 10 ** 5: 819, 2 * 10 ** 5: 2219}
    for X in (10 ** 3, 10 ** 4, 10 ** 5, 2 * 10 ** 5):
        I = integral(X)
        print("X = %7d: predicted S*I(X) ~ %8.1f   observed (family_survey.py) = %d" % (X, S * I, observed[X]))


if __name__ == "__main__":
    main()
