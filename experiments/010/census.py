"""Exponent-42 census through order 335. See census.md. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement, combinations
from math import comb
from nine import representatives


def linear_maps(a):
    for images in product(range(1, 2**a), repeat=a):
        result = [0]
        for v in images:
            result += [x ^ v for x in result]
        if len(set(result)) == 2**a:
            yield result


def parity(x):
    return -1 if x.bit_count() % 2 else 1


def diagonal(a, b, signs, beta, alpha):
    def mul(g, h):
        z, u, x = g
        w, v, y = h
        scale = parity(x & beta)*(2**u[0] if alpha else 1)
        return ((z+scale*w) % 7, tuple((s+parity(x & k)*t) % 3
                                       for s,t,k in zip(u,v,signs)), x ^ y)
    return list(product(range(7), product(range(3), repeat=b), range(2**a))), mul


def a4(a, b, alpha, beta, gamma):
    def mul(g, h):
        z, v, i, x, j = g
        w, u, k, y, l = h
        rot = 1 + (u-1+i) % 3 if u else 0
        scale = (2**(alpha*i+gamma*j))*(-1)**(beta*x)
        return ((z+scale*w) % 7, v ^ rot, (i+k) % 3, x ^ y, (j+l) % 3)
    return list(product(range(7), range(4), range(3), range(2**(a-2)), range(3**(b-1)))), mul


def singer(twist):
    cycle = (1,2,4,3,6,7,5)
    def mul(g, h):
        v, i, j = g
        u, k, l = h
        scale = 2**(twist*j)
        w = cycle[(i+scale*cycle.index(u)) % 7] if u else 0
        return (v ^ w, (i+scale*k) % 7, (j+l) % 3)
    return list(product(range(8),range(7),range(3))), mul


def module(sign, a, b, swap):
    def mul(g, h):
        x, y, i, j = g
        u, v, k, l = h
        if swap and j:
            u, v = v, u
        return ((x+3**(a*(4*i+3*j))*u) % 7, (y+3**(b*(4*i+3*j))*v) % 7,
                (i+sign**j*k) % 3, j ^ l)
    return list(product(range(7),range(7),range(3),range(2))), mul


def models():
    for a,b in [(1,1),(2,1),(1,2),(3,1),(2,2)]:
        basis = list(linear_maps(a))
        for signs in combinations_with_replacement(range(2**a), b):
            for beta in range(2**a):
                if (signs,beta) != min((tuple(sorted(f[k] for k in signs)),f[beta]) for f in basis):
                    continue
                for alpha in range(1+(0 in signs)):
                    yield ('diag',a,b,signs,beta,alpha), diagonal(a,b,signs,beta,alpha)
        if a >= 2:
            for args in product(range(2), range(a-1), range(b)):
                if args[0] and args[2]:  # absorb A4 abelianisation into the free C3
                    continue
                yield ('A4',a,b,*args), a4(a,b,*args)
        if a == 3:
            for t in range(2):
                yield ('Singer',t), singer(t)
    for a,b in combinations_with_replacement(range(6),2):
        if (a,b) <= tuple(sorted((-a % 6,-b % 6))):
            yield ('C6',a,b), module(1,a,b,False)
    for a,b in combinations_with_replacement((0,3),2):
        yield ('S3',a,b), module(-1,a,b,False)
    yield ('S3','standard'), module(-1,2,4,True)


def analyse(name, group):
    elements,mul = group
    n = len(elements)
    ids = {g:i for i,g in enumerate(elements)}
    table = [[ids[mul(x,y)] for y in elements] for x in elements]
    assert table[0] == list(range(n)) and all(row[0] == i and len(set(row)) == n
                                               for i,row in enumerate(table))
    # Associativity on a generating set in the first variable suffices.
    reached = {0}
    gens = []
    for i in range(n):
        if i in reached:
            continue
        gens.append(i)
        stack = list(reached)
        while stack:
            x = stack.pop()
            for s in gens:
                y = table[s][x]
                if y not in reached:
                    reached.add(y)
                    stack.append(y)
    for s in gens:
        for x in range(n):
            assert table[table[s][x]] == [table[s][y] for y in table[x]], name
    powers = [[0]*n]
    for _ in range(42):
        powers.append([table[x][i] for i,x in enumerate(powers[-1])])
    assert powers[42] == powers[0] and all(powers[d] != powers[0] for d in (6,14,21))
    axes = [sorted(set(powers[d])-{0}) for d in (21,28,36)]
    adj = {x:frozenset(y for B in axes if B is not A for y in B if table[x][y]==table[y][x])
           for A in axes for x in A}
    classes = []
    for A in axes:
        byrow = defaultdict(list)
        for x in A:
            byrow[adj[x]].append(x)
        classes.append(list(byrow.values()))
    def signature(s,t):
        cells = Counter(zip(powers[s], powers[t]))
        return tuple(sorted(Counter(cells.values()).items()))
    return name,tuple(signature(*pair) for tag,pair in representatives()),classes,adj,powers,table


def lift(left, right):
    _,_,L,E,P,T = left
    _,_,R,F,Q,U = right
    def partition(parts, graph):
        return {row[0]:(i,len(row),len(graph[row[0]])) for i,side in enumerate(parts)
                for row in side}
    A, B = partition(L,E), partition(R,F)
    match = {}
    def extend():
        if len(match)==len(A):
            return True
        x = max((x for x in A if x not in match),key=lambda x:len(E[x] & match.keys()))
        for y in B:
            if A[x]!=B[y] or y in match.values():
                continue
            if all((u in E[x]) == (v in F[y]) for u,v in match.items()):
                match[x] = y
                if extend():
                    return True
                del match[x]
        return False
    assert extend()
    rows = {row[0]:row for side in R for row in side}
    f = {0:0}
    def generators(row, power, p):
        return [x for x in row if x==min(power[j][x] for j in range(1,p))]
    for p,side in zip((2,3,7),L):
        for row in side:
            targets = rows[match[row[0]]]
            for x,y in zip(generators(row,P,p),generators(targets,Q,p),strict=True):
                for j in range(1,p):
                    f[P[j][x]]=Q[j][y]
    n=len(T)
    image = [U[U[f[P[21][x]]][f[P[28][x]]]][f[P[36][x]]] for x in range(n)]
    assert sorted(image)==list(range(n))
    assert all(image[P[t][x]]==Q[t][image[x]] for x in range(n) for t in range(42))
    return image


def graph_signature(record):
    _,_,parts,edges,_,_ = record
    axes = [{v for row in part for v in row} for part in parts]
    return tuple(tuple(sorted((len(row),tuple(len(edges[row[0]] & side) for side in axes))
                              for row in part)) for part in parts)


def roots(record):
    return tuple(record[4][d].count(0) for d in (2,3,6,7))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    byorder = defaultdict(list)
    for name,group in models():
        byorder[len(group[0])].append(analyse(name,group))
    assert set(byorder)=={42,84,126,168,252,294}
    for n,data in byorder.items():
        hits = []
        assert len(data) == {42:6,84:9,126:10,168:13,252:19,294:17}[n]
        for g,h in combinations(data,2):
            assert (roots(g)==roots(h)) == (g[1]==h[1]) == (graph_signature(g)==graph_signature(h))
            if g[1]!=h[1]:
                continue  # A joint fibre histogram already disproves that test.
            lift(g,h)
            hits.append((g[0],h[0]))
        print(n,len(data),comb(len(data),2),comb(len(data),2)-len(hits),len(hits))
        for hit in hits:
            print('verified all 42 residues',hit)
        assert len(hits)==(3 if n==294 else 0)


if __name__=='__main__':
    main()
