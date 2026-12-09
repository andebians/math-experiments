"""Referee's helper functions (written from the text of gridhp.tex only)."""
from itertools import product


def S_of(sides):
    N = 1
    for n in sides:
        N *= n
    return sum((N // n) * (n * n // 2) for n in sides)


def c_of(sides):
    """c(D) exactly as in Theorem 1 of the note (sides >= 2 assumed)."""
    k = sum(1 for n in sides if n % 2 == 0)
    if k == 0:
        return 1
    if len(sides) == 2 and 2 in sides and any(n % 2 == 1 for n in sides):
        # {n1,n2} = {2,n} with n odd
        return 2
    return k + 2 ** (k - 1) - 1


def formula(sides):
    return S_of(sides) - c_of(sides)


def sorted_boxes(maxN, minside=2):
    """All non-decreasing tuples of sides >= minside with product <= maxN (r >= 1)."""
    out = []

    def rec(prefix, prod, lo):
        n = lo
        while prod * n <= maxN:
            t = prefix + (n,)
            out.append(t)
            rec(t, prod * n, n)
            n += 1

    rec((), 1, minside)
    return out


def ordered_boxes(maxN, minside=2):
    """All tuples (every order) of sides >= minside with product <= maxN (r >= 1)."""
    out = []

    def rec(prefix, prod):
        n = minside
        while prod * n <= maxN:
            t = prefix + (n,)
            out.append(t)
            rec(t, prod * n)
            n += 1

    rec((), 1)
    return out


def points(sides):
    return list(product(*[range(1, n + 1) for n in sides]))


def dist(u, v):
    return sum(abs(a - b) for a, b in zip(u, v))


def length(order):
    return sum(dist(order[t], order[t + 1]) for t in range(len(order) - 1))
