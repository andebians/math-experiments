"""Exact regression checks for the A_n constructions. Python 3.9+, no dependencies."""
from itertools import combinations_with_replacement as multisets, combinations
from collections import Counter
from math import gcd

def embed(v,n):
    assert n >= 4 and len(v) in (4,5) and sum(v)==0
    if sum(z>0 for z in v)>2:
        v=[-z for z in v]
    pos=sorted(z for z in v if z>0)
    neg=sorted(-z for z in v if z<0)
    M=pos[-1]
    x,y={},{}
    r=len(v)-2
    d=neg[0]
    case='mixed' if len(pos)==2 else 'single'
    if len(pos)==2:
        x[1]=-pos[0]
        if r==3:
            x[2]=neg[1]
            y[2]=x[1]+x[2]
    elif r==2:
        x[1]=neg[1]
    elif neg[0]!=neg[-1]:
        d=neg[1]
        x[1],x[2]=neg[0],neg[-1]
        y[2]=x[1]+x[2]
    else:
        u=neg[0]
        x={1:-4*u,2:u,3:-u}
        y={2:-3*u,3:-2*u}
        r,d=4,-2*u
        case='exception'
    for i in range(r,n):
        x[i]=M*2**(i-r)
        y[i]=x[i]-d
    x[n]=-d
    return [0]+[x[i] for i in range(1,n+1)]+[y[i] for i in range(2,n)],case

def check(v,n):
    z,case=embed(v,n)
    assert len(set(z))==len(z)==2*n-1
    # Vertices 0, 1..n, n+1..2n-2. Build edges independently.
    edges=[(0,i) for i in range(1,n+1)]
    edges += [(i,n-1+min(max(i,2),n-1)) for i in range(1,n+1)]
    edges += [(j,j+1) for j in range(n+1,2*n-2)]
    assert len(edges)==3*n-3
    def odd(a):
        a=abs(a)
        return a//(a & -a)
    allowed={odd(t) for t in v}
    assert all(odd(z[i]-z[j]) in allowed for i,j in edges)
    cycle=[0,2,n+1,1,0] if len(v)==4 else [0,3,n+2,n+1,2,0]
    diff=sorted(z[j]-z[i] for i,j in zip(cycle,cycle[1:]))
    assert diff in (sorted(v),sorted(-a for a in v))
    return case

def run(limit=30):
    counts=Counter()
    for k in (3,4,5):
        for j in range(1,k//2+1):
            for neg in multisets(range(1,limit+1),k-j):
                for p in ([0] if j==1 else range(1,sum(neg)//2+1)):
                    M=sum(neg)-p
                    v=[M]+([p] if p else [])+[-a for a in neg]
                    if M>limit or gcd(*v)!=1 or any(-a in v for a in v):
                        continue
                    t=v
                    while len(t)<5:
                        t=t.copy()
                        a=min(t,key=abs)
                        t.remove(a)
                        t=[2*b for b in t]+[a,a]
                        assert sum(t)==0 and all(-b not in t for b in t)
                    for n in (4,5,6,7,10,30):
                        if k==4:
                            counts['direct4',check(v,n)]+=1
                        counts['to5_from'+str(k),check(t,n)]+=1
    for n in range(4,101):
        B=3*n*2**n
        check([1,B,B**2,B**3,-(1+B+B**2+B**3)],n)
    print(counts)
    print(sum(counts.values()),'embeddings plus 97 level witnesses')
if __name__=='__main__':
    run()
