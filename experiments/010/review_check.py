"""Independent checks for the review of 523e4c5. Python 3.10+, assertions on."""
from collections import Counter, defaultdict
from itertools import product, permutations

# Two cyclic subgroups per colour. Entries count generators, with 0 reserved.
X = (1, 1, 1)
Y = (1, 2, 2)
Z = (1, 6, 6)
I = range(3)
PERMS = [(0,) + p for p in permutations((1, 2))]


def relation(bits):
    return tuple(tuple(int(i == 0 or j == 0 or bits & (1 << (2*i+j-3)) != 0)
                       for j in I) for i in I)


def flip(a):
    return tuple(zip(*a))


def order(a, p, q):
    return tuple(a[i][j] for i in p for j in q)


def profile_test(P, Q, mult):
    # Compute independence directly by cross multiplication, without logarithms.
    d = [sum(row) for row in P]
    joint = Counter()
    ok = simple = True
    for i in range(len(mult)):
        joint[P[i], Q[i]] += mult[i]
    for value in set(d):
        block = [i for i in range(len(mult)) if d[i] == value]
        left, right = Counter(), Counter()
        for i in block:
            left[P[i]] += mult[i]
            right[Q[i]] += mult[i]
        simple &= min(len(left), len(right)) == 1
        ok &= all(joint[a, b]*sum(left.values()) == left[a]*right[b]
                  for a in left for b in right)
    return tuple(sorted(joint.values())), ok, simple


def exhaustive():
    # Graph isomorphism and the two observations are canonicalised separately.
    # Each X atom has multiplicity 1, so sums below are actual X degrees.
    classes = defaultdict(set)
    simple_classes = defaultdict(set)
    all_types = set()
    for A, B, C in product(map(relation, range(16)), repeat=3):
        W = tuple(tuple(C[i][j]*sum(A[k][i]*B[k][j] for k in I)
                        for j in I) for i in I)
        full = min((order(A, x, y), order(B, x, z), order(C, y, z))
                   for x, y, z in product(PERMS, repeat=3))
        cut = min((order(A, x, y), order(B, x, z))
                  for x, y, z in product(PERMS, repeat=3))
        weight = min(order(W, y, z) for y, z in product(PERMS, repeat=2))
        jy, iy, sy = profile_test(flip(A), C, Y)
        jz, iz, sz = profile_test(flip(B), flip(C), Z)
        classes[cut, weight, jy, jz].add((full, iy and iz))
        simple_classes[cut, weight].add((full, sy and sz))
        all_types.add(full)
    print('4096 labelled graphs, full isomorphism types', len(all_types))
    for data in (classes, simple_classes):
        eligible = [bucket for bucket in data.values() if any(ok for _, ok in bucket)]
        assert all(len(bucket) == 1 for bucket in eligible)
        print('observation classes', len(data), 'passing buckets', len(eligible),
              'ambiguous passing buckets 0')


def example(n, extra):
    # Independent support model for F_7 semidirect C6, with optional odd factor.
    # A Y atom is 0 or a centre 1..7 of a cyclic subgroup of order three.
    # A Z atom is 0 or the full set of nonzero translations.
    ys = list(product(range(8), repeat=n))
    zs = list(product(range(2), repeat=n))
    masks = lambda v: frozenset(i for i, x in enumerate(v) if x)
    Y0 = {(y, t): 2**len(masks(y))*(14 if t else 1)
          for y in ys for t in range(1+extra)}
    Z0 = {(z, t): 6**len(masks(z))*(6 if t else 1)
          for z in zs for t in range(1+extra)}
    for U, V, is_z in ((Y0, Z0, False), (Z0, Y0, True)):
        joint, left, right, mass = (Counter() for _ in range(4))
        for (u, t), count in U.items():
            s = masks(u)
            q = frozenset((v, k) for v, k in V if masks(v).isdisjoint(s) and not (k and t))
            joint[u, q] += count
            left[u] += count
            right[q] += count
            mass[s] += count
        assert all(joint[u, q]*mass[masks(u)] == left[u]*right[q] for u, q in joint)
        if is_z:
            assert len(left) == len(mass)
    print('support labels', n, 'odd factor', 21 if extra else 1, 'Z determined by support')


if __name__ == '__main__':
    exhaustive()
    for n in (1, 2, 3):
        for extra in (0, 1):
            example(n, extra)


def grid():
    # Four order-three atoms. Two P profiles of the same size, twice each.
    # Keep the X cut fixed, then try every YZ matrix, including dependent ones.
    J = range(5)
    mult = (1, 2, 2, 2, 2)
    A = ((1,1,1,1,1), (1,1,1,0,0), (1,0,0,1,1))
    B = ((1,1,1), (1,1,1), (1,1,1))
    py = [(0,) + p for p in permutations(range(1,5))]
    stabiliser = [p for p in py if set(p[1:3]) in ({1,2}, {3,4})]
    buckets, coarse = defaultdict(set), defaultdict(set)
    for bits in range(256):
        C = tuple(tuple(int(i == 0 or j == 0 or bits & (1 << (2*i+j-3)) != 0)
                        for j in I) for i in J)
        W = tuple(tuple(C[i][j]*sum(A[k][i]*B[k][j] for k in I)
                        for j in I) for i in J)
        full = min(order(C, p, z) for p, z in product(stabiliser, PERMS))
        weight = min(order(W, p, z) for p, z in product(py, PERMS))
        jy, ok, simple = profile_test(flip(A), C, mult)
        # Every Z profile towards X is full. Its joint sizes follow from C.
        buckets[weight, jy].add((full, ok, simple))
        coarse[weight].add((full, ok, simple))
    passing = [b for b in buckets.values() if any(ok and not simple for _,ok,simple in b)]
    assert passing and all(len(b) == 1 for b in passing)
    ambiguous = [b for b in coarse.values() if len(b)>1 and any(t[1] for t in b)]
    assert ambiguous
    print('grid: 256 graphs, nonconstant independent buckets', len(passing),
          'ambiguous without joint sizes', len(ambiguous))


if __name__ == '__main__':
    grid()
