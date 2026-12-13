"""Direct power-map check for the bilinear examples. No GAP needed."""
from collections import Counter, defaultdict
from itertools import product
from check import signature


def multiply(x, y, dot, invert):
    a,b,c,d,e,f,i,h = x
    A,B,C,D,E,F,j,k = y
    s = 1-2*i
    u,v = (a*C+b*D,0) if dot else (a*C,b*C)
    return ((a+A)%3,(b+B)%3,(c+s*C)%3,(d+s*D)%3,
            (e+s*(E+u))%3,(f+s*(F+v))%3,i^j,(h+(s if invert else 1)*k)%7)


def maps(q,dot,invert):
    # The line-times-vector map needs only one input coordinate in B.
    # The dot product needs only one output coordinate in W.
    dims = [3]*6+[2,q]
    dims[5 if dot else 3] = 1
    xs = list(product(*(range(d) for d in dims)))
    number = {x:i for i,x in enumerate(xs)}
    row = [0]*len(xs)
    powers = []
    for _ in range(6*q):
        powers.append(row)
        row = [number[multiply(xs[j],x,dot,invert)] for j,x in zip(row,xs)]
    assert not any(row)
    assert all(any(powers[6*q//p]) for p in (2,3,7) if 6*q%p==0)
    return powers


def match(g,h,by_row):
    def index(P):
        points = list(zip(P[21],P[28],P[36]))
        rows,cols = defaultdict(set),defaultdict(set)
        for x,y,z in points:
            if x:
                rows[x].add(y)
                cols[y].add(x)
        for y in P[28]:
            cols[y]  # include degree zero
        return points,rows,cols
    left,R,C = index(g)
    right,S,D = index(h)
    lookup = {v:i for i,v in enumerate(right)}
    assert len(lookup)==len(right)
    X = dict(zip(sorted(R),sorted(S),strict=True))
    Z = dict(zip(sorted(set(g[36])),sorted(set(h[36])),strict=True))
    def ymap(A,B):
        def reps(P,E,T):
            return sorted((len(T[y]),y) for y in E if 0<y<P[2][y])
        Y = {0:0}
        for (i,y),(j,v) in zip(reps(g,A,C),reps(h,B,D),strict=True):
            if not by_row:
                assert i==j
            Y[y],Y[g[2][y]] = v,h[2][v]
        return Y
    Y = ymap(C,D)
    if by_row:
        local = {x:ymap(R[x],S[X[x]]) for x in R}
    else:
        local = {y:dict(zip(sorted(C[y]),sorted(D[Y[y]]),strict=True)) for y in C}
    def send(x,y,z):
        if not x:
            return 0,Y[y],Z[z]
        if by_row:
            return X[x],local[x][y],Z[z]
        return local[y][x],Y[y],Z[z]
    image = [lookup[send(*v)] for v in left]
    assert sorted(image)==list(range(len(left)))
    return {t for t in range(42) if all(image[a]==h[t][b] for a,b in zip(g[t],image))}


def test_pairs(g,h,invert):
    X = {t for t in range(42) if t%2 and not t%3}
    Y = {t for t in range(42) if not t%2 and t%3}
    all_t = set(range(42))
    assert match(g,h,True)==all_t-Y and match(g,h,False)==all_t-X
    def distinct(a,b):
        rows = defaultdict(set)
        for x,y in zip(a,b):
            rows[x].add(y)
        return len(set(map(frozenset,rows.values())))
    for t,u in product(X,Y):
        extra = 7 if t%7 and u%7 else 1
        assert distinct(g[t],g[u])==(3+extra if invert else 4*extra)
        assert distinct(h[t],h[u])==(9+extra if invert else 10*extra)
    print(len(X)*len(Y),'separating pairs,',861-len(X)*len(Y),'matched')


def compare(q,invert=False):
    g,h = maps(q,False,invert),maps(q,True,invert)
    assert all(signature(a)==signature(b) for a,b in zip(g,h))
    if q==7:
        test_pairs(g,h,invert)
    s,t = (3,4) if q==1 else (21,28)
    for system,n in ((g,3),(h,9)):
        rows = defaultdict(set)
        for x,y in zip(system[s],system[t]):
            rows[x].add(y)
        assert rows[0]==set(system[t]) and len(rows[0])==243
        del rows[0]
        assert len(rows)==(189 if invert else 27) and all(len(r)==9 for r in rows.values())
        classes = Counter(map(frozenset,rows.values()))
        assert sorted(classes.values())==[len(rows)//n]*n
        print(len(system[0]),'elements,',len(system),'residues,',(s,t),
              'distinct active rows',len(classes),'multiplicity',len(rows)//n)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    compare(1)
    compare(7)
    compare(7,True)
