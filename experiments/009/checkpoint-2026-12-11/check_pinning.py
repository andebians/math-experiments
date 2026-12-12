"""Small exhaustive tests of two fixed hitting sets and free positions."""
from itertools import combinations, product


def optimum(h, family):
    best = -1
    for c in product(range(3), repeat=h):
        if all({1,2} <= {c[i] for i in S} for S in family):
            best = max(best, min(sum(c[i] == 0 for i in S) for S in family))
    return best


def arms(d, count):
    n = 2
    E = []
    blocks = []
    for i in range(count):
        top = 2**(d-1)-1
        lab = [0] + list(range(n, n+top))
        n += top
        b = list(range(d*i, d*i+d))
        blocks.append(set(b))
        for x in range(top):
            for j in range(d-1):
                if not x >> j & 1:
                    E.append((lab[x], lab[x | (1<<j)], b[j]))
        E.append((lab[top], 1, b[-1]))

    H = [a | b for a,b in combinations(blocks,2)]
    h = d*count
    if h <= 10:
        # Each colour must meet all but at most one arm.
        # With at least four arms, two arms must carry both colours.
        assert optimum(h,H) == 2*d-4+(count == 3)
    free = [i for i in range(h) if i%d >= 2]
    seen = {}
    for bits in product(range(2), repeat=len(free)):
        c = [i%d for i in range(h)]
        for i,x in zip(free,bits):
            c[i] = x
        labels = list(range(n))
        for colour in (0,1):
            p = list(range(n))
            for u,v,i in E:
                if c[i] == colour:
                    a,b = p[u],p[v]
                    p = [a if z == b else z for z in p]
            if colour == 0:
                labels = p
            else:
                labels = list(zip(labels,p))
        hits = [pair for pair in combinations(range(n),2)
                if labels[pair[0]] == labels[pair[1]]]
        assert hits
        for pair in hits:
            seen[pair] = seen.get(pair,0)+1
    assert max(seen.values()) <= 2**(len(free)-(2*d-4))
    print(d,count,n,len(seen),max(seen.values()))


if __name__ == '__main__':
    for d,count in [(2,3),(2,4),(2,5),(3,3),(3,4),(4,3),(4,4)]:
        arms(d,count)
    for k in range(2,6):
        # All k-sets on 2k-1 points cannot be hit by two disjoint sets.
        assert optimum(2*k-1,list(combinations(range(2*k-1),k))) == -1
