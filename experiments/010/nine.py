"""Nine power tests at exponent 42 and a small obstruction outside groups."""
from collections import Counter
from itertools import combinations, product
from math import gcd

P = (2, 3, 7)
PAIRS = list(combinations(range(42), 2))


def crt(residues):
    return next(t for t in range(42) if all(t % p == residues[p] for p in P))


def representatives():
    for k in P:
        i, j = (p for p in P if p != k)
        a = crt({i: 1, j: 0, k: 0})
        b = crt({i: 0, j: 1, k: 0})
        c = crt({i: 0, j: 0, k: 1})
        yield ('link', k), ((a+c) % 42, (b+c) % 42)
        yield ('weight', k), (a, b)
        tag = {2: 1, 3: 2, 7: 2}
        yield ('cut', k), (c, crt({i: tag[i], j: tag[j], k: 0}))


def reduce_pair(t, u):
    for k in P:
        if t % k and u % k:
            return 'link', k
    for k in P:
        if not (t % k or u % k):
            return 'weight', k
    for v in (t, u):
        kept = [p for p in P if v % p]
        if len(kept) == 1:
            return 'cut', kept[0]
    return 'constant', 0  # zero and a unit


def coverage():
    reps = dict(representatives())
    assert len(reps) == 9
    for key, pair in reps.items():
        assert reduce_pair(*pair) == key
    classes = Counter(reduce_pair(t,u) for t,u in PAIRS)
    assert sum(classes.values()) == 861 and len(classes) == 10
    print('test / representatives / assigned pairs')
    for key,pair in reps.items():
        print(key, pair, classes[key])
    print('zero and a unit', classes['constant',0])


# Six groups of order 42. Elements are (a,i,j) in C7 by (C3 by C2).
def order42():
    histograms = set()
    for sign, alpha, beta in product((1,-1),(1,2),(1,6)):
        if sign == -1 and alpha != 1:
            continue

        def mul(x,y):
            a,i,j = x
            b,r,s = y
            return ((a+alpha**i*beta**j*b) % 7, (i+sign**j*r) % 3, (j+s) % 2)

        points = list(product(range(7),range(3),range(2)))
        identity = (0,0,0)
        assert all(mul(x,identity) == mul(identity,x) == x for x in points)
        assert all(mul(mul(x,y),z) == mul(x,mul(y,z))
                   for x,y,z in product(points,repeat=3))
        hist = Counter()
        for x in points:
            y = identity
            for t in range(1,43):
                y = mul(y,x)
                if y == identity:
                    hist[t] += 1
                    break
            else:
                raise AssertionError(x)
        row = tuple(hist[d] for d in (1,2,3,6,7,14,21,42))
        histograms.add(row)
        print((sign,alpha,beta),row)
    assert len(histograms) == 6


# A non-group control. Indices are 0..3, with coefficients in F_p^*.
# Each state is a sorted tuple (prime, index, coefficient) of length <= 2.
def states(sigma):
    out = [()]
    for p in P:
        out.extend(((p,i,a),) for i in range(4) for a in range(1,p))
    for p,q in combinations(P,2):
        for i in range(4):
            j = sigma[i] if (p,q) == (2,7) else i
            out.extend(((p,i,a),(q,j,b)) for a,b in product(range(1,p),range(1,q)))
    return out


def power(x,t):
    return tuple((p,i,a*t % p) for p,i,a in x if a*t % p)


def graph(S):
    nbr = {}
    for x in S:
        if len(x) == 2:
            (p,i,_),(q,j,_) = x
            nbr[p,i,q] = j
            nbr[q,j,p] = i
    return nbr


def components(S,nbr):
    todo = {x[0][:2] for x in S if len(x)==1}
    sizes = []
    while todo:
        stack = [todo.pop()]
        seen = set()
        while stack:
            p,i = stack.pop()
            if (p,i) in seen:
                continue
            seen.add((p,i))
            for q in P:
                if q != p:
                    stack.append((q,nbr[p,i,q]))
        todo.difference_update(seen)
        sizes.append(len(seen))
    return sorted(sizes)


def control():
    X,Y = states([1,2,3,0]),states([1,0,3,2])
    nx,ny = graph(X),graph(Y)
    assert len(set(X)) == len(set(Y)) == 117
    assert components(X,nx) == [12] and components(Y,ny) == [6,6]
    for S in (X,Y):
        T = set(S)
        for x in S:
            assert power(x,1) == x
            for t in range(42):
                assert power(x,t) in T
                for u in range(42):
                    assert power(power(x,t),u) == power(x,t*u)
    for t,u in PAIRS:
        # An edge can project to either endpoint. If both projections occur,
        # the two singleton permutations must respect that edge matching.
        required = []
        for p,q in combinations(P,2):
            if any(v%p and not v%q for v in (t,u)) and any(
                    v%q and not v%p for v in (t,u)):
                required.append((p,q))
        assert len(required) <= 2
        perm = {}
        for p in P:
            if p in perm:
                continue
            perm[p] = list(range(4))
            stack = [p]
            while stack:
                a = stack.pop()
                for b in P:
                    if b in perm or tuple(sorted((a,b))) not in required:
                        continue
                    perm[b] = [ny[a,perm[a][nx[b,i,a]],b] for i in range(4)]
                    stack.append(b)
        f = {():()}
        for x in X[1:]:
            if len(x)==1:
                (p,i,a), = x
                f[x] = ((p,perm[p][i],a),)
                continue
            (p,i,a),(q,j,b) = x
            if any(v%p and not v%q for v in (t,u)):
                h = perm[p][i]
            elif any(v%q and not v%p for v in (t,u)):
                h = ny[q,perm[q][j],p]
            else:
                h = i
            f[x] = ((p,h,a),(q,ny[p,h,q],b))
        assert set(f.values()) == set(Y)
        assert all(f[power(x,v)] == power(f[x],v) for x in X for v in (t,u))
    print('non-group control: all 861 pairs OK, components 12 vs 6+6')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    coverage()
    order42()
    control()
