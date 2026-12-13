"""Theorem B. Exhaust all labelled incidence matrices on two active points
per side (plus origins), with one uniform relation. No group assumption."""
from collections import Counter
from itertools import product


def recover(fixed, moving, full, size):
    # Masks index subsets of the active U points. Each column sees the origin.
    count = []
    for query in range(1 << size):
        a = sum(query & mask == query for mask in fixed)
        b = sum(query & mask == query for mask in moving)
        if full:
            assert a and b % a == 0
            b //= a
        count.append(b)
    for bit in range(size):
        for mask in range(1 << size):
            if not mask & (1 << bit):
                count[mask] -= count[mask | (1 << bit)]
    return Counter({i:c for i,c in enumerate(count) if c})


def check(size):
    origin = (1 << size)-1
    total = 0
    for v,w,full in product(product(range(origin+1),repeat=2),
                            product(range(origin+1),repeat=2),(False,True)):
        fixed = (origin,)+v
        moving = [x & y for x in (fixed if full else (origin,)) for y in w]
        assert recover(fixed,moving,full,size)==Counter(w)
        total += 1
    print(total,'labelled cases checked')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check(2)
    check(3)
