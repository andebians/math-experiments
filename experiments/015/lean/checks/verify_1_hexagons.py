"""Exact checks. Each pair (u,v) represents u+v*sqrt(9361)."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt
from collections import Counter
if not __debug__: raise RuntimeError("enable assertions")
D=9361
assert isqrt(D)**2<D
R2=(Q(169,2),Q(1,2))
r2=(Q(169,2),Q(-1,2))
def scale(t,x): return tuple(t*a for a in x)
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def times(x,y):
    a,b=x;c,d=y
    return (a*c+D*b*d,a*d+b*c)
assert times(R2,r2)==(4800,0)
assert plus(R2,r2)==(169,0)
# Check angles independently in coordinates (x,y*sqrt(3)).
def turn(v):
    x,y=v
    return ((x-3*y)/2,(x+y)/2)
def orbit(v):
    S=[v]
    for _ in range(5): S.append(turn(S[-1]))
    assert turn(S[-1])==v and len(set(S))==6
    return S
def dot(v,w):return v[0]*w[0]+3*v[1]*w[1]
A=orbit((Q(1),Q(0)))
B=orbit((Q(1,2),Q(1,6))) # actual B unit vectors are sqrt(3) times these
assert all(dot(a,a)==1 for a in A) and all(3*dot(b,b)==1 for b in B)
def rank(S):
    rows=[[1,x,y,x*x,x*y,y*y] for x,y in S]
    i=0
    for j in range(6):
        k=next((k for k in range(i,6) if rows[k][j]),None)
        if k is None: continue
        rows[i],rows[k]=rows[k],rows[i]
        rows[i]=[Q(a,rows[i][j]) for a in rows[i]]
        for k in range(i+1,6):
            rows[k]=[a-rows[k][j]*b for a,b in zip(rows[k],rows[i])]
        i+=1
    return i
assert rank(A)==rank(B)==5
print('evaluation ranks:',rank(A),rank(B))
# R*r*sqrt(3) = 120
assert 3*times(R2,r2)[0]==120**2
C=Counter(169-240*dot(a,b) for a,b in product(A,B))
assert C=={49:12,169:12,289:12}
print('cross lengths and counts:',{isqrt(int(k)):n for k,n in C.items()})
for S,h,f in [(A,R2,1),(B,r2,3)]:
    coeffs=Counter(2-2*f*dot(a,b) for a,b in combinations(S,2))
    assert coeffs=={1:6,3:6,4:3}
    assert all(scale(t,h)[1] for t in coeffs)
    print(sum(coeffs.values()),'irrational internal squares')
for n in range(5,10005):
    a,b,c=n*n-2*n-1,n*n+1,n*n+2*n-1
    h=4*n*(n*n-1)
    assert a*a==b*b-h and c*c==b*b+h
    P=3*b**4-4*h*h
    assert P==(n*n-4*n+1)*(n*n+4*n+1)*(3*n*n-1)*(n*n-3)>0
    if n==5:assert Q(P,3*16)==D
print('10000 parameters: progression, positivity and factorisation verified')
# Distinct fields among small parameters: squarefree class of Delta(n).
def parity_class(ns):
    odd={}
    for n in ns:
        p=2
        while p*p<=n:
            while n%p==0: n//=p; odd[p]=odd.get(p,0)^1
            p+=1
        if n>1: odd[n]=odd.get(n,0)^1
    return frozenset(p for p,e in odd.items() if e)
classes={parity_class([n*n-4*n+1,n*n+4*n+1,3*n*n-1,n*n-3,3]) for n in range(5,205)}
assert len(classes)==200 and frozenset() not in classes
print('n = 5..204: 200 distinct nontrivial square classes of Delta')
# No three of the twelve vertices are collinear. The proof is in Section 8;
# this is a numerical control at 60 digits.
from decimal import Decimal as Dm, getcontext
getcontext().prec=60
_s3=Dm(3).sqrt(); _sD=Dm(D).sqrt()
_R=((169+_sD)/2).sqrt(); _r=((169-_sD)/2).sqrt()
_c=[Dm(1),_s3/2,Dm(1)/2,Dm(0),-Dm(1)/2,-_s3/2,Dm(-1),-_s3/2,-Dm(1)/2,Dm(0),Dm(1)/2,_s3/2]
_pt=lambda rad,k:(rad*_c[k%12],rad*_c[(k-3)%12])
_P=[_pt(_R,2*i) for i in range(6)]+[_pt(_r,2*i+1) for i in range(6)]
_m=min(abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])) for a,b,c in combinations(_P,3))
assert _m>1
assert all(abs(((p[0]-q[0])**2+(p[1]-q[1])**2).sqrt()-v)<Dm('1e-50')
           for p in _P[:6] for q in _P[6:] for v in [min([7,13,17],key=lambda v:abs(((p[0]-q[0])**2+(p[1]-q[1])**2).sqrt()-v))])
print('no three of the twelve vertices collinear: least determinant %.3f' % _m)
# Cubic example in Q[t]/(t^3-3t^2-2t+1).
def poly(x):return (Q(x),Q(0),Q(0))
def add(*args):return tuple(map(sum,zip(*args)))
def mul(x,y):
    r=[Q(0)]*5
    for i,u in enumerate(x):
        for j,v in enumerate(y): r[i+j]+=u*v
    for k in [4,3]:
        r[k-1]+=3*r[k]; r[k-2]+=2*r[k]; r[k-3]-=r[k]
    return tuple(r[:3])
def sq(x):return mul(x,x)
T=(0,1,0); H=add(T,poly(1))
def p(t):return t**3-3*t*t-2*t+1
assert p(3)<0<p(4) and p(-1)*p(1)!=0
X=[(Q(0),Q(0)),(Q(2),Q(0)),(Q(1),Q(1)),(Q(1),Q(-1)),(Q(8,5),Q(4,5)),(Q(8,5),Q(-4,5))]
Y=list(product([0,-2],repeat=2))
assert rank(X)==5 and rank(Y+[Y[0],Y[0]])==4
for (x,y),(u,v) in product(X,Y):
    dx=add(scale(x,T),scale(-1,H),poly(-u))
    dy=add(scale(y,H),poly(-1-v))
    assert add(mul(sq(dx),H),mul(sq(dy),T))==scale(6+2*u+y*y-2*x*(1+u)-2*y*(1+v),mul(T,H))
print('cubic control: ranks 5 and 4, all 24 cross-squares rational')
