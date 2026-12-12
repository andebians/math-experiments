"""Branch checks for experiment 010. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from itertools import product
from functools import lru_cache
from math import gcd, lcm
from nine import PAIRS

P = (2,3,7)


def inspect(colour, graph):
    groups = defaultdict(list)
    for x,p in colour.items():
        groups[p, frozenset(graph[x])].append(x)
    rows = list(groups)
    deg = {}
    for p,S in rows:
        deg[p,S] = tuple(sum(colour[y] == q for y in S) for q in P if q != p)
        for q in P:
            if q == p:
                continue
            nbr = [(q,T) for t,T in rows if t == q and groups[q,T][0] in S]
            assert len(nbr) <= 2
            if len(nbr) == 2:
                a,b = sorted(nbr,key=lambda z: len(z[1]))
                assert a[1] < b[1]
                assert len(groups[a]) % q == 0 and (len(groups[b])+1) % q == 0
    anchors = {}
    for p,S in rows:
        if S:
            top = [T for q,T in rows if q == p and S <= T]
            anchors[p,S] = max(top,key=len)
            assert all(T <= anchors[p,S] for T in top)
    keys = defaultdict(list)
    for z,top in anchors.items():
        if min(deg[z]) > 0:
            keys[z[0],top] += [deg[z]]*len(groups[z])
    mult = Counter((p,tuple(sorted(K))) for (p,_),K in keys.items())
    return len(rows), len(set(anchors.values())), mult


def group_check():
    # S3 x C2 x C7, using C3 by C2 for the first factor.
    elements = list(product(range(3), range(2), range(2), range(7)))
    def mul(x,y):
        a,b,c,d = x
        i,j,k,l = y
        return ((a+(-1)**b*i)%3,b^j,c^k,(d+l)%7)
    def order(x):
        y = (0,)*4
        for n in range(1,43):
            y = mul(y,x)
            if y == (0,)*4:
                return n
        raise AssertionError(x)
    assert lcm(*map(order,elements)) == 42
    col = {x:order(x) for x in elements if order(x) in P}
    graph = {x:{y for y in col if col[x]!=col[y] and mul(x,y)==mul(y,x)} for x in col}
    n,k,keys = inspect(col,graph)
    assert (n,k)==(4,3) and len(keys)==3 and max(keys.values())==1
    print('order 84: 4 classes, 3 families, unique keys')


# One cyclic generator orbit is encoded by (role, row, index).
prime = dict(A=2,B=3,C=7,D=2,F=3)


def control(side):
    blocks = {}
    for row in range(2):
        for role,size in dict(A=7,B=2,C=6,D=(3,9)[row^side],F=6 if not row else 0).items():
            blocks[role,row] = [(role,row,i) for i in range(size//(prime[role]-1))]
    vertices = [v for block in blocks.values() for v in block]
    edges = []
    for row in range(2):
        for a,b in ('AB','BC','CD','AF'):
            for x,y in product(blocks[a,row],blocks[b,row]):
                edges.append(tuple(sorted((x,y),key=lambda v:prime[v[0]])))
    def generators(v):
        return [(v,i) for i in range(1,prime[v[0]])]
    states = [()]+[(x,) for v in vertices for x in generators(v)]
    graph = {x:set() for v in vertices for x in generators(v)}
    for a,b in edges:
        for x,y in product(generators(a),generators(b)):
            graph[x].add(y)
            graph[y].add(x)
            states.append((x,y))
    n,k,keys = inspect({x:prime[x[0][0]] for x in graph},graph)
    assert (n,k)==(9,8) and max(keys.values())==2
    sizes = []
    unseen = set(graph)
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            x = stack.pop()
            size += 1
            stack.extend(graph[x] & unseen)
            unseen -= graph[x]
        sizes.append(size)
    return set(states), vertices, edges, sorted(sizes)


def power(x,t):
    return tuple((v,i*t%prime[v[0]]) for v,i in x if i*t%prime[v[0]])


def pairs_check():
    X,V,E,s = control(0)
    Y,W,F,t = control(1)
    assert s != t and len(X)==len(Y)==215

    @lru_cache(None)
    def witness(a,b):
        # Try the four choices for identifying the B and C rows.
        for u,v in product(range(2),repeat=2):
            swap = dict(A=0,F=0,B=u,C=v,D=1)
            f = {(r,j,i):(r,j^swap[r],i) for r,j,i in V}
            assert set(f.values()) == set(W)
            def key(edge,perm):
                p,q = [prime[z[0]] for z in edge]
                one = any(m%p and not m%q for m in (a,b))
                two = any(m%q and not m%p for m in (a,b))
                return p,q,perm[edge[0]] if one else None,perm[edge[1]] if two else None
            buckets = defaultdict(list)
            identity = {z:z for z in W}
            for edge in F:
                buckets[key(edge,identity)].append(edge)
            g = {}
            for edge in E:
                options = buckets[key(edge,f)]
                if not options:
                    break
                g[edge] = options.pop()
            else:
                def image(x):
                    if not x:
                        return ()
                    if len(x)==1:
                        return ((f[x[0][0]],x[0][1]),)
                    return tuple(zip(g[tuple(z[0] for z in x)], (x[0][1],x[1][1])))
                return {x:image(x) for x in X}
        raise AssertionError((a,b))

    for a,b in PAIRS:
        f = witness(gcd(a,42),gcd(b,42))
        assert set(f.values())==Y
        assert all(f[power(x,j)]==power(f[x],j) for j in (a,b) for x in X)
    print('outside groups: 215 states, all',len(PAIRS),'pairs OK, components',s,t)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    group_check()
    pairs_check()
