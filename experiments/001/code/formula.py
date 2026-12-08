"""Closed formula of Theorem 1 for M(D), the maximum Manhattan length of a Hamiltonian path on the box D=[n1]x...x[nr]."""
from math import prod
def S(dims):
    N = prod(dims)
    return sum((N // n) * (n * n // 2) for n in dims)
def predicted(dims):
    dims = sorted(dims)
    k = sum(1 for n in dims if n % 2 == 0)
    s = S(dims)
    if k == 0:
        return s - 1
    val = s - k - 2 ** (k - 1) + 1
    if len(dims) == 2 and dims[0] == 2 and dims[1] % 2 == 1:
        val -= 1  # exceptional family 2 x odd
    return val
