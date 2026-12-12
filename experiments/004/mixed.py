"""Search diagonal actions on F_7^n by S3 x C2^2 x C3^2. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import factorial

# Binary dual vector 1 denotes the sign character. The other bits come
# from the two central involutions. The ternary component is a line or 0.
def moves():
    for f in [lambda a: a ^ ((a & 2) >> 1),
              lambda a: a ^ ((a & 2) << 1),
              lambda a: (a & 1) | ((a & 2) << 1) | ((a & 4) >> 1)]:
        yield [5*f(x//5)+x%5 for x in range(40)]
    for i in range(1, 4):
        yield [x+(x%5 == i)-(x%5 == i+1) for x in range(40)]


def representatives(n):
    # Work a binary multiset at a time. A new binary projection determines
    # a full orbit block. Only its stabiliser acts on the remaining labels.
    gens = list(moves())
    group = [tuple(range(8))]
    for h in group:
        for g in gens[:3]:
            t = tuple(g[5*x]//5 for x in h)
            if t not in group:
                group.append(t)
    assert len(group) == 24
    covered = 0
    for binrow in combinations_with_replacement(range(8), n):
        images = [tuple(sorted(h[x] for x in binrow)) for h in group]
        if min(images) != binrow:
            continue
        stabiliser = [h for h,img in zip(group,images) if img == binrow]
        # Generate the stabiliser incrementally.
        subgroup = [tuple(range(8))]
        basis = []
        for h in stabiliser:
            if h in subgroup:
                continue
            basis.append(h)
            for j in subgroup:
                for g in basis:
                    t = tuple(g[x] for x in j)
                    if t not in subgroup:
                        subgroup.append(t)
        assert len(subgroup) == len(stabiliser)
        local = [[5*h[x//5]+x%5 for x in range(40)] for h in basis]+gens[3:]
        blocks = [combinations_with_replacement(range(5*b,5*b+5),m)
                  for b,m in Counter(binrow).items()]
        seen = set()
        for row in product(*blocks):
            cols = sum(row, ())
            if cols in seen:
                continue
            seen.add(cols)
            queue = [cols]
            for vertex in queue:
                for perm in local:
                    y = tuple(sorted(perm[x] for x in vertex))
                    if y not in seen:
                        queue.append(y)
                        seen.add(y)
            yield cols
        covered += len(set(images))*len(seen)
    assert covered == factorial(39+n)//(factorial(39)*factorial(n))


def fibres(cols):
    # h in complement, grouped by order and support of fixed coordinates.
    # The ternary index labels a kernel line, also used for central vectors.
    out = Counter()
    for b, c in product(range(8), range(5)):
        mask = sum(1 << i for i,x in enumerate(cols)
                   if not ((x//5 & b).bit_count() % 2) and (x%5 in (0,c) or not c))
        m = 2 if c else 1
        d = 2 if b else 1
        if b & 1:
            out[d*(3 if c else 1), mask] += 3*m
        else:
            out[d*(3 if c else 1), mask] += m
            out[3*d, mask] += 2*m
    assert sum(out.values()) == 216
    return out


def invariants(cols):
    n = len(cols)
    base = fibres(cols)
    full = (1 << n)-1
    row = defaultdict(Counter)
    for (d,mask), mult in base.items():
        row[d][mask] += mult*7**(n-mask.bit_count())
    # S3 supplies noncommuting 2,3, and central factors supply commuting ones.
    # Each of orders 2 and 3 needs a nonidentity action and some fixed vector.
    if not all(any(m != full for m in row[d]) and any(row[d]) for d in (2,3)):
        return None
    counts = Counter()
    for (d,mask), mult in base.items():
        lifts = mult*7**(n-mask.bit_count())
        counts[d] += lifts
        counts[7*d] += mult*7**n-lifts
    assert sum(counts.values()) == 216*7**n
    orders = tuple(counts[i] for i in (1,2,3,6,7,14,21,42))
    # A common witness for 2 and 3 preserves this joint histogram.
    hist = Counter()
    for support in range(1, 1 << n):
        profile = tuple(sum(v for mask,v in row[d].items() if mask & support == support)
                        for d in (2,3,6))
        hist[profile] += 6**support.bit_count()
    assert sum(hist.values()) == 7**n-1
    return orders, tuple(sorted(hist.items()))


def pairs(counts):
    return sum(v*(v-1)//2 for v in counts.values())


def incidence(cols):
    n = len(cols)
    masks = Counter()
    for (d,m),k in fibres(cols).items():
        masks[d == 2, m] += k
    def permuted(perm):
        return tuple(sorted((tag,sum(1<<perm[i] for i in range(n) if m>>i&1),k)
                            for (tag,m),k in masks.items()))
    return min(permuted(perm) for perm in permutations(range(n)))


def intersections(cols):
    out = Counter()
    F = fibres(cols)
    for (d,m),k in F.items():
        for (e,l),j in F.items():
            out[d == 2,e == 2,m.bit_count(),l.bit_count(),(m&l).bit_count()] += k*j
    return tuple(sorted(out.items()))


def search(n):
    orders, joint = Counter(), defaultdict(list)
    total = 0
    for cols in representatives(n):
        total += 1
        data = invariants(cols)
        if data:
            orders[data[0]] += 1
            joint[data].append(cols)
    pairwise = complete = candidates = 0
    for rows in joint.values():
        if len(rows) < 2:
            continue
        candidates += len(rows)*(len(rows)-1)//2
        pairwise += pairs(Counter(intersections(x) for x in rows))
        complete += pairs(Counter(incidence(x) for x in rows))
    print(n, total, sum(orders.values()), pairs(orders), candidates, pairwise, complete, flush=True)
    assert complete == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in range(1,7):
        search(n)
