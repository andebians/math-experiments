"""Classify mixed faces from the same GAP exports as coverage.py."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import sys
from extended import orders,read


def mixed(g):
    return all(0 < sum(len(g.adj[x]&B) for x in A) < len(A)*len(B)
               for A,B in combinations(g.axes,2))


def profiles(g,i,both):
    # Theorem 5 includes the identity. For the double degree test the
    # origin is kept separate and the two active degrees are used.
    A,B = [S for j,S in enumerate(g.axes) if i!=j]
    tables = defaultdict(Counter)
    for u in g.axes[i] | (set() if both else {g.zero}):
        p,q = (frozenset(S if u==g.zero else S&g.adj[u]) for S in (A,B))
        key = (len(p),len(q)) if both else len(p)
        tables[key][p,q] += 1
    constant = independent = True
    for C in tables.values():
        R,T = Counter(),Counter()
        for (p,q),k in C.items():
            R[p] += k
            T[q] += k
        constant &= min(len(R),len(T))==1
        total = sum(C.values())
        independent &= all(C[p,q]*total==R[p]*T[q] for p in R for q in T)
    return constant,independent


def saturated(g):
    X,Y,Z = g.axes
    p = {u:g.adj[u]&X for u in Y|Z}
    labels = {}
    for y,z in product(Y,Z):
        key = len(p[y]),len(p[z]),len(p[y]&p[z])
        edge = z in g.adj[y]
        if labels.setdefault(key,edge)!=edge:
            return False
    return True


def blocks(g):
    X,Y,Z = g.axes
    B = {x for x in X if Z<=g.adj[x]}
    if any(not Y<=g.adj[x] for x in B):
        return False
    if any((g.adj[z]&X)!=B for z in Z if g.adj[z]&Y):
        return False
    for A,D in ((X-B,Y),(Y,X)):
        points = [x for x in A if g.adj[x]&Z]
        law = {}
        for x,y in combinations(points,2):
            p,q = g.adj[x]&Z,g.adj[y]&Z
            if p!=q and p&q:
                return False
            k = len(g.adj[x]&g.adj[y]&D)
            if law.setdefault(k,p==q)!=(p==q):
                return False
    return True


def main(directory):
    counts = Counter()
    print('order id normal7 theorem5 theorem3 double saturation blocks first')
    for n in orders():
        _,data = read(directory/f'order{n}.txt',n)
        for i,g in sorted(data.items()):
            if not mixed(g):
                continue
            q = n
            while q%7==0:
                q //= 7
            normal = len(g.axes[2])+1==n//q
            t5,t3 = map(all,zip(*(profiles(g,j,False) for j in (1,2))))
            double = all(profiles(g,j,True)[0] for j in range(3))
            tests = dict(T5=t5,T3=t3,double=double,saturation=saturated(g),blocks=blocks(g))
            first = next((key for key,val in tests.items() if val),'none')
            print(n,i,int(normal),*map(int,tests.values()),first)
            counts[first]+=1
    assert counts==dict(T5=75,T3=2,double=29,saturation=1,blocks=2)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main(Path(sys.argv[1]))
