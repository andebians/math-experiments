# Sanity test of the lift lemma: T prime, T does not divide n, T^k > n  ==>
# minimal (k+1)-boxes of T*n are exactly (minimal k-box of n) + [T].
import sys
from functools import lru_cache
def boxes(n,k,lo=1):
    # sorted k-tuples >= lo with product n
    if k==1:
        if n>=lo: yield (n,)
        return
    d=lo
    while d**k<=n:
        if n%d==0:
            for rest in boxes(n//d,k-1,d): yield (d,)+rest
        d+=1
def surf(b):
    tot=0
    for i in range(len(b)):
        p=1
        for j,x in enumerate(b):
            if j!=i: p*=x
        tot+=p
    return tot
def minimal(n,k):
    best=None;res=[]
    for b in boxes(n,k):
        s=surf(b)
        if best is None or s<best: best=s;res=[b]
        elif s==best: res.append(b)
    return best,sorted(res)
def isprime(m):
    if m<2: return False
    i=2
    while i*i<=m:
        if m%i==0: return False
        i+=1
    return True
bad=0;tested=0
for k in (2,3,4):
    N={2:400,3:300,4:120}[k]
    for n in range(1,N+1):
        b0,m0=minimal(n,k)
        for T in range(2,60):
            if not isprime(T) or n%T==0 or T**k<=n: continue
            b1,m1=minimal(T*n,k+1)
            expect=sorted(tuple(sorted(b+(T,))) for b in m0)
            tested+=1
            if m1!=expect or b1!=n+T*b0:
                bad+=1; print('VIOLATION',k,n,T,m0,m1)
print('tested',tested,'violations',bad)
# the known 3D tie lifted to dimension 4 with the smallest admissible prime above n0^(1/3)
