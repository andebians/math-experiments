"""Revised Theorem 4 using two pairs, adding (28,9) only for the odd factor. Python 3.10+, run with assertions enabled."""
from collections import Counter, defaultdict
from random import Random
from entropy import affine, cyclic_action, direct, mass


def check(m, n, extra):
    r = 7**m + 1
    factors = [affine(0, m)]*n
    if extra:
        factors.append(cyclic_action(3, 2))
    elements, mul = direct(*factors)
    zero = elements[0]
    cuts = [(21, 2)] + ([(28, 9)] if extra else [])
    rows = [defaultdict(set) for _ in cuts]
    weights = Counter()
    for g in elements:
        powers = [zero]
        for _ in range(42):
            powers.append(mul(powers[-1], g))
        assert powers[42] == zero
        for k, (a, b) in enumerate(cuts):
            rows[k][powers[a]].add(powers[pow(b, 6, 42)])
        weights[powers[28], powers[36]] += 1
    X = list(rows[0])
    Y = list(dict.fromkeys(y for y, z in weights))
    Z = list(dict.fromkeys(z for y, z in weights))
    assert len(X) == r**n
    P = {u: frozenset(x for x in X if u in rows[0][x]) for u in Y+Z}
    all_pairs, used = Counter(), Counter()
    for y in Y:
        for z in Z:
            w = weights[y, z]
            a, b = len(P[y]), len(P[z])
            c = len(P[y] & P[z])
            assert (a, b) == (weights[y, zero], weights[zero, z])
            all_pairs[a, b, c] += 1
            if w:
                assert w == c and w*len(X) == a*b
                used[a, b, c] += 1
    assert all(used[t] in (0, count) for t, count in all_pairs.items()) == (not extra)

    # Cut labels from restrictions on each involution coordinate, in reverse order.
    cut = {u: frozenset(n-1-i for i in range(n) if len({x[i] for x in P[u]}) < r)
           for u in P}
    # Give the weight view new names. Recover supports without accessing cut names.
    rng = Random(42)
    rng.shuffle(Y)
    rng.shuffle(Z)
    matrix = [[weights[y, z] for z in Z] for y in Y]
    y0, z0 = Y.index(zero), Z.index(zero)
    left = [i for i, row in enumerate(matrix) if row[z0] == 2*r**(n-1)]
    right = [j for j, w in enumerate(matrix[y0]) if w == r**(n-1)]
    adj = [frozenset(j for j, w in enumerate(row) if w) for row in matrix]
    rev = [frozenset(i for i, w in enumerate(col) if w) for col in zip(*matrix)]
    L = {i for i in left if len(adj[i]) == max(len(adj[k]) for k in left)}
    R = {j for j in right if len(rev[j]) == max(len(rev[k]) for k in right)}
    parts = list({frozenset(R - adj[i]) for i in L})
    assert len(parts) == n and set().union(*parts) == R and sum(map(len, parts)) == len(R)
    other = [L - rev[next(iter(part))] for part in parts]
    assert all(L - rev[j] == opp for part, opp in zip(parts, other) for j in part)
    labels_y = [frozenset(k for k, part in enumerate(parts) if part - row) for row in adj]
    labels_z = [frozenset(k for k, part in enumerate(other) if part - row) for row in rev]
    # Align once using a representative per probe component, then check every point.
    perm = [next(iter(cut[Z[next(iter(part))]])) for part in parts]
    assert sorted(perm) == list(range(n))
    for axis, U, Q, labels in [(1, Y, adj, labels_y), (2, Z, rev, labels_z)]:
        p, q, s, joint = Counter(), Counter(), Counter(), Counter()
        for u, profile, label in zip(U, Q, labels):
            assert cut[u] == {perm[k] for k in label}
            p[P[u]] += 1
            q[profile] += 1
            s[label] += 1
            joint[P[u], profile] += 1
        if axis == 2:
            # One X profile per support. A Z cut is never queried.
            assert len(p) == len(s)
            assert all(len({P[u] for u, lab in zip(U, labels) if lab == tag}) == 1
                       for tag in s)
        elif extra:
            actual = Counter(map(frozenset, rows[1].values()))
            assert sorted(actual.values()) == sorted(joint.values())
            assert mass(actual)*mass(s) == mass(p)*mass(q)
        else:
            assert all((j in adj[i]) == labels_y[i].isdisjoint(labels_z[j])
                       for i in range(len(Y)) for j in range(len(Z)))
        degrees = Counter(map(len, (P[u] for u in U)))
        assert (mass(joint)*mass(degrees) == mass(p)*mass(q)) == (n == 1)
    print(len(elements), cuts + [(28, 36)], 'probe components', n, 'eligible missing',
          sum(v-used[t] for t, v in all_pairs.items() if t[0]*t[1] == len(X)*t[2]))


if __name__ == '__main__':
    check(2, 1, False)
    check(1, 2, False)
    check(1, 2, True)
