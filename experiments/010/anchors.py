"""Factor-by-factor power counts for anchors.md. Standard library, Python 3.10+."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

P = (2, 3, 7)
PROJ = (21, 28, 36)


def factor(m, n=1, t=1):
    """C_m by C_n, with the generator acting by t."""
    assert pow(t, n, m) == 1
    out = Counter()
    for a, b in product(range(m), range(n)):
        x = y = 0
        active = {}
        for k in range(1, 43):
            x, y = (x + pow(t, y, m)*a) % m, (y+b) % n
            if k in PROJ:
                active[k] = int((x, y) != (0, 0))
        assert (x, y) == (0, 0)
        mask = tuple(active[k] for k in PROJ)
        assert sum(mask) <= 1
        out[mask] += 1
    return out


def check(factors, kind):
    # One bit per factor. Retain multiplicities of actual group elements.
    counts = Counter({(0, 0, 0): 1})
    for f in factors:
        counts = Counter({tuple(2*x+y for x, y in zip(a, b)): u*v
                          for a, u in counts.items() for b, v in f.items()})
    assert sum(counts.values()) == prod(sum(f.values()) for f in factors)
    sizes = {(i, a[i]): v for a, v in counts.items() for i in range(3)
             if a[i] and sum(map(bool, a)) == 1}
    axes = [[x for x in sizes if x[0] == i] for i in range(3)]
    graph = {x: frozenset(y for y in sizes if x[0] != y[0] and not x[1] & y[1])
             for x in sizes}
    total = lambda S: sum(sizes[x] for x in S)
    for i, j in combinations(range(3), 2):
        cells = Counter()
        for a, v in counts.items():
            cells[a[i], a[j]] += v
        for x in axes[i]:
            for y in axes[j]:
                w = cells[x[1], y[1]]
                assert w == sizes[x]*sizes[y]*(1+total(graph[x] & graph[y]))*(y in graph[x])
    rows = {x: tuple(graph[x].intersection(side) for side in axes) for x in sizes}
    greatest = all(any(all(graph[y] <= graph[z] for y in s) for z in s)
                   for r in rows.values() for s in r if s)
    width = max(len({graph[y] for y in s}) for r in rows.values() for s in r)
    print(sum(counts.values()), kind, 'greatest', greatest, 'max neighbours', width)
    if kind == 'boundary':
        assert not greatest and width == 3
        return
    assert greatest
    if kind == 'path':
        # D14 x S3. Recover endpoints from the middle weight matrix.
        assert len(axes[1]) == len(axes[2]) == 1
        b, c = axes[1][0], axes[2][0]
        assert c in graph[b] and not rows[b][0] & rows[c][0]
        assert (total(rows[b][0]), total(rows[c][0])) == (7, 3)
        assert all(graph[x] == {b} for x in rows[b][0])
        assert all(graph[x] == {c} for x in rows[c][0])
        return
    assert width >= 2**kind
    for i, side in enumerate(axes):
        blocks = defaultdict(list)
        assert any(total(graph[x]) == total(sizes)-total(side) for x in side)
        for x in side:
            blocks[tuple(map(total, rows[x]))].append(x)
        for block in blocks.values():
            assert any(len({rows[x][j] for x in block}) == 1 for j in range(3) if j != i)
        for j in range(i+1, 3):
            assert any(y not in graph[x] for x in side for y in axes[j])


if __name__ == '__main__':
    s, d, f = factor(3, 2, 2), factor(7, 2, 6), factor(7, 3, 2)
    check([d, s], 'path')
    check([s, s, factor(7)], 'boundary')
    for n in range(1, 7):
        check([factor(p) for p in P] + [s]*n + [d, f], n)
