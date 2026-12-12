"""Exact arithmetic and path checks for the orientation bound."""
from itertools import combinations_with_replacement, combinations, product
from math import prod
from bisect import bisect_left
from itertools import accumulate


def arithmetic():
    tests = 0
    for m in range(1, 9):
        for sizes in combinations_with_replacement(range(2, 9), m):
            prefix = list(accumulate(sizes))
            base = prod(2**(s-1)-1 for s in sizes)
            b = sizes[0]
            for K in range(1, sum(sizes)+1):
                j = bisect_left(prefix, K)
                assert (base * 2**(j+1))**b >= (2**b-2)**K
                tests += 1
    print('inequalities', tests)


def paths(sizes):
    # One cube of dimension s-1 followed by a closing edge per arm.
    n = 2
    edges = []
    for i,s in enumerate(sizes):
        top = 2**(s-1)-1
        lab = [0] + list(range(n, n+top))
        n += top
        for x in range(top):
            for j in range(s-1):
                if not x >> j & 1:
                    edges.append((lab[x], lab[x | 1<<j], i, j))
        edges.append((lab[top], 1, i, s-1))

    def components(palette, colour):
        labels = list(range(n))
        for u,v,i,j in edges:
            if palette[i] >> j & 1 == colour:
                a,b = labels[u], labels[v]
                labels = [a if t == b else t for t in labels]
        return labels

    seen = {}
    k = sum(sorted(sizes)[:2])
    for palette in product(*(range(1, 2**s-1) for s in sizes)):
        red,blue = (components(palette,c) for c in (0,1))
        hits = 0
        for u,v in combinations(range(n),2):
            if red[u] != red[v] or blue[u] != blue[v]:
                continue
            hits += 1
            for old in seen.setdefault((u,v), []):
                # A reversal on a class with two values must cost at least k
                # in total changed class weight. Ignore inactive reversals.
                active = [i for i in range(len(sizes))
                          if any(w in (u,v) and w >= 2 for x,y,r,j in edges
                                 if r == i for w in (x,y))]
                if any(old[i] != palette[i] for i in active):
                    assert sum(s for s,p,q in zip(sizes,old,palette) if p != q) >= k
            seen[u,v].append(palette)
        assert hits
    print(sizes, n, len(seen), max(map(len,seen.values())))


if __name__ == '__main__':
    arithmetic()
    for case in [(2,2,2,2,2), (2,3,4), (3,3,3), (3,4,4)]:
        paths(case)
