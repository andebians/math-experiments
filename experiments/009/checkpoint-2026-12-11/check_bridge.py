"""Exhaustive bounded test of the arithmetic bridge. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd


def subsets(x):
    out = [0]
    for u in x:
        out += [v+u for v in out]
    return out


def minimal(x):
    return sum(x) == 0 and 0 not in subsets(x)[1:-1]


def relation(x):
    # A smallest proper signed dependence, up to overall sign.
    for size in range(2, len(x)):
        for signs in product((-1,0,1), repeat=len(x)):
            if sum(map(abs,signs)) != size:
                continue
            if sum(u*s for u,s in zip(x,signs)) == 0:
                return [[i for i,s in enumerate(signs) if s == t]
                        for t in (1,-1,0)]


def reduce_case(x, parts):
    p,q,r = parts
    assert p and q and r
    assert minimal([x[i] for i in p]+[-x[i] for i in q])
    known = set(p+q)
    todo = p+r
    y = [2*u if i in p else u for i,u in enumerate(x)]
    assert sum(y[i] for i in todo) == 0
    while todo:
        for mask in range(1,1 << len(todo)):
            block = [i for j,i in enumerate(todo) if mask >> j & 1]
            if sum(y[i] for i in block) == 0:
                break
        assert minimal([y[i] for i in block])
        assert len(block) < len(x) and set(block).intersection(p)
        known.update(block)
        todo = [i for i in todo if i not in block]
    assert len(known) == len(x)


def corner_edges(d):
    if d == 1:
        return [(0,1)]
    h = 1 << (d-1)
    old = corner_edges(d-1)
    return old + [(a+h,b+h) for a,b in old] + [(0,h),(h-1,2*h-1)]


def embed(x,k):
    j = len(x)
    i = min(range(j), key=lambda i: x[i] & -x[i])
    u = x[i]
    d = k-j
    extra = [Fraction(u,2**h) for h in range(1,d+1)]
    directions = list(x[:i]+x[i+1:])+extra
    closing = Fraction(u,2**d)
    assert minimal(directions+[closing])
    assert sum(directions)+closing == 0
    assert len(set(subsets(directions))) == 2**(k-1)
    a = k//2
    left = subsets(directions[:a])
    right = subsets([-v for v in directions[a:]])
    assert right[-1]-left[-1] == closing
    assert len(set(left+right)) == len(left)+len(right)-1
    assert 2**d*closing == u
    for values,steps in [(left,directions[:a]),(right,[-v for v in directions[a:]])]:
        edges = corner_edges(len(steps))
        assert len(edges) == 3*len(values)//2-2
        assert {values[b]-values[a] for a,b in edges} == set(steps)


if __name__ == '__main__':
    # Primitive multisets modulo scaling by positive rationals.
    pool = [x for x in range(-12,13) if x and all(x % p for p in (5,7,11))]
    for j in range(3,9):
        counts = Counter()
        for x in combinations_with_replacement(pool,j):
            if gcd(*x) != 1 or not minimal(x):
                continue
            i = min(range(j), key=lambda i: x[i] & -x[i])
            padded = list(x)
            for _ in range(10-j):
                half = Fraction(padded.pop(i),2)
                padded[i:i] = [half,half]
            assert minimal(padded)
            parts = relation(x)
            if parts:
                reduce_case(x,parts)
                counts['reduced'] += 1
            else:
                for k in range(j,11):
                    embed(x,k)
                counts['direct'] += 1
        print(j,counts['direct'],counts['reduced'])
    # A larger dissociated example with a negative minimum-valuation term.
    for j in range(3,10):
        x = tuple(-3**i for i in range(j-1))
        x += (-sum(x),)
        assert minimal(x) and relation(x) is None
        embed(x,11)
