"""Lemma 3.2 from two pairs alone, plus a nonconstant table. Python 3.10+."""
from collections import Counter, defaultdict
from entropy import affine, cyclic_action, direct


def observe(group):
    elements, mul = group
    zero = elements[0]
    # Iterations of the second map of (21,2) give the odd face projection.
    cut = defaultdict(set)
    weight = Counter()
    for g in elements:
        powers = [zero]
        for _ in range(36):
            powers.append(mul(powers[-1], g))
        odd = g
        for _ in range(6):
            odd = mul(odd, odd)
        cut[odd].add(powers[21])
        weight[powers[28], powers[36]] += 1
    Y = {y for y, z in weight}
    Z = {z for y, z in weight}
    tables = []
    for U, V, w in [(Y, Z, weight), (Z, Y, Counter({(z,y):k for (y,z),k in weight.items()}))]:
        blocks = defaultdict(Counter)
        for u in U:
            p = frozenset(cut[u])
            q = frozenset(v for v in V if w[u, v])
            assert len(p) == w[u, zero]
            blocks[len(p)][p, q] += 1
        tables.append(blocks)
    return tables


def forced(block):
    rows, cols = Counter(), Counter()
    for (p, q), k in block.items():
        rows[p] += k
        cols[q] += k
    if min(len(rows), len(cols)) != 1:
        return False
    return block == Counter({(p, q): min(rows[p], cols[q]) for p in rows for q in cols})


if __name__ == '__main__':
    for m, n in [(1, 1), (2, 1), (1, 2)]:
        Y, Z = observe(affine(m, n))
        a, b = 3**m, 7**n
        assert {d: sum(v.values()) for d, v in Y.items()} == {
            1+a*b: 1, 1+a: 2*b, 1: (a-1)*(1+2*b)}
        assert all(forced(v) for blocks in (Y, Z) for v in blocks.values())
        print(6*a*b, 'two-pair margins force each table')
    # S3 as the affine group of order six over the field of three elements.
    S = ([(a, i) for a in range(3) for i in range(2)],
         lambda x, y: ((x[0]+(-1)**x[1]*y[0]) % 3, x[1]^y[1]))
    Y, Z = observe(direct(S, S, cyclic_action(3, 2)))
    table = Y[4]
    assert not forced(table)
    assert sorted(sorted(k for (u, q), k in table.items() if u == p)
                  for p in {u for u, q in table}) == [[2, 28], [2, 28]]
    print(756, 'both profiles vary at degree four, rows (2,28), (2,28)')
