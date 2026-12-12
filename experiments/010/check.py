"""Experiment 010. Python 3.10+, standard library. See NOTE.md."""
from collections import Counter, deque
from itertools import product
from math import lcm


def multiply(x, y, m, side):
    # Coordinates (a,b,i,j,k,e) stand for ((a,b), c^i k1^j k2^k tau^e).
    a,b,i,j,k,e = x
    u,v,h,r,s,f = y
    if e:
        if side == 'G':
            h,r = (h+2*s)%4, r^(h%2)
        else:
            r ^= s
    return ((a+(-1)**i*u)%m, (b+(-1)**(i+e)*v)%m,
            (i+h)%4, j^r, k^s, e^f)


def signature(parent):
    # Strip incoming trees, then record each directed cycle up to rotation.
    indeg = Counter(parent)
    children = [[] for _ in parent]
    queue = deque(i for i in range(len(parent)) if not indeg[i])
    while queue:
        x = queue.popleft()
        y = parent[x]
        children[y].append(tuple(sorted(children[x])))
        indeg[y] -= 1
        if not indeg[y]:
            queue.append(y)
    components = []
    for x in range(len(parent)):
        cycle = []
        while indeg[x]:
            indeg[x] = 0
            cycle.append(tuple(sorted(children[x])))
            x = parent[x]
        if cycle:
            components.append(min(tuple(cycle[i:]+cycle[:i]) for i in range(len(cycle))))
    return sorted(components)


def test(m):
    elements = list(product(range(m), range(m), range(4), range(2), range(2), range(2)))
    index = {x:i for i,x in enumerate(elements)}
    maps = [[0]*len(elements) for _ in range(2)]
    saved = []
    period = lcm(4,m)
    for t in range(period):
        assert signature(maps[0]) == signature(maps[1])
        if t in (2,m):
            saved.append(maps)
        maps = [[index[multiply(elements[y], x, m, side)]
                 for x,y in zip(elements,row)] for row,side in zip(maps,'GH')]
    assert all(not any(row) for row in maps)
    scores = []
    for sq,odd_map in zip(*saved):
        roots = Counter(sq)
        scores.append(sum(roots[x]*roots[sq[x]]*roots[odd_map[x]] for x in range(len(elements))))
    assert scores[0]-scores[1] == 128*m**4*(m-1)
    if m == 3:
        assert scores == [223488,202752]
        for n in range(1,21):
            assert len({scores[0]**i*scores[1]**(n-i) for i in range(n+1)}) == n+1
    print(f'm={m} order={len(elements)} matching maps={period} scores={scores}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for m in (3,5,7,9):
        test(m)
