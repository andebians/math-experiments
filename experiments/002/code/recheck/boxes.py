#!/usr/bin/env python3
"""
boxes.py -- generic exact enumeration of k-boxes (multisets of k positive integers
with given product) and their half-surfaces.  Written from scratch, stdlib only.
Used for Claims 6, 7 and 8.  Nothing here assumes squarefreeness.
"""
from functools import lru_cache
from math import isqrt


def is_prime(n):
    """Deterministic primality by trial division (fine for n < ~10^13)."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    f = 5
    while f * f <= n:
        if n % f == 0 or n % (f + 2) == 0:
            return False
        f += 6
    return True


def factorize(n):
    """Prime factorisation by trial division: dict prime -> exponent."""
    assert n >= 1
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def divisors_from_factorization(fac):
    divs = [1]
    for p, e in fac.items():
        divs = [d * p ** i for d in divs for i in range(e + 1)]
    return sorted(divs)


@lru_cache(maxsize=None)
def divisors(n):
    return tuple(divisors_from_factorization(factorize(n)))


def k_boxes(n, k, divs=None, lo=1):
    """Yield every nondecreasing k-tuple (a_1 <= ... <= a_k) of positive integers
    with product n and a_1 >= lo.  'divs' = sorted list of all divisors of n (or of
    a multiple of n); if omitted it is computed by trial division."""
    if divs is None:
        divs = divisors(n)
    if k == 1:
        if n >= lo:
            yield (n,)
        return
    for d in divs:
        if d < lo:
            continue
        if d ** k > n:
            break
        if n % d == 0:
            for rest in k_boxes(n // d, k - 1, divs, d):
                yield (d,) + rest


def half_surface(box, n=None):
    if n is None:
        n = 1
        for a in box:
            n *= a
    return sum(n // a for a in box)


def surface_table(n, k, divs=None):
    """dict: half-surface -> sorted list of all k-boxes of volume n with that half-surface."""
    tab = {}
    for box in k_boxes(n, k, divs):
        tab.setdefault(half_surface(box, n), []).append(box)
    return tab


def minimal_boxes(n, k, divs=None):
    """(Smin, sorted list of minimal k-boxes, number of all k-boxes, next smallest S or None)"""
    tab = surface_table(n, k, divs)
    keys = sorted(tab)
    total = sum(len(v) for v in tab.values())
    return keys[0], sorted(tab[keys[0]]), total, (keys[1] if len(keys) > 1 else None)


def primes_upto(n):
    sv = bytearray([1]) * (n + 1)
    sv[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(sv[i * i::i]))
    return [i for i in range(n + 1) if sv[i]]


def sieve_flags(n):
    sv = bytearray([1]) * (n + 1)
    sv[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(sv[i * i::i]))
    return sv
