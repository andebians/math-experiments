#!/usr/bin/env python3
# Independent exact verification of explicit members of the family:
# for each (s,u): nine values are distinct primes; rows/columns boxes tie; brute force over ALL 3^9
# distributions of the nine primes over three sides (= all divisor triples of the squarefree n).
import sys, itertools
M=[1367,277,87,107,1877,193,238,61,2273]; B=[59,1,-1,-1,65,1,1,-1,71]
def is_prime(n):
    if n<2: return False
    if n%2==0: return n==2
    d=3
    while d*d<=n:
        if n%d==0: return False
        d+=2
    return True
def check(s,u):
    v=[M[k]*s+B[k]*u for k in range(9)]
    assert all(is_prime(x) for x in v), "not all prime"
    assert len(set(v))==9
    n=1
    for x in v: n*=x
    rows=tuple(sorted([v[0]*v[1]*v[2],v[3]*v[4]*v[5],v[6]*v[7]*v[8]]))
    cols=tuple(sorted([v[0]*v[3]*v[6],v[1]*v[4]*v[7],v[2]*v[5]*v[8]]))
    F=lambda t:t[0]*t[1]+t[0]*t[2]+t[1]*t[2]
    assert F(rows)==F(cols) and rows!=cols
    best=None; arg=set(); second=None
    for a in itertools.product(range(3),repeat=9):
        x=[1,1,1]
        for k in range(9): x[a[k]]*=v[k]
        f=F(x); t=tuple(sorted(x))
        if best is None or f<best: second=best; best=f; arg={t}
        elif f==best: arg.add(t)
        elif second is None or f<second: second=f
    assert best==F(rows) and arg=={rows,cols}, "NOT exactly two minimisers"
    return v,n,rows,cols,best,second
if __name__=="__main__":
    pts=[]
    for line in open(sys.argv[1]):
        p=line.split(); pts.append((int(p[0][2:]),int(p[1][2:])))
    K=int(sys.argv[2]) if len(sys.argv)>2 else len(pts)
    for s,u in pts[:K]:
        v,n,rows,cols,best,second=check(s,u)
        print("s=%d u=%d  OK: exactly two minimal boxes; n=%d\n    primes=%s\n    box1=%s\n    box2=%s\n    F=%d  (next smallest %d)"%(s,u,n,v,rows,cols,best,second))
    print("verified %d members"%min(K,len(pts)))
