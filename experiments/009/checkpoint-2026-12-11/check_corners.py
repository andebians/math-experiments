"""Recursive two-terminal graphs. Python 3.10+, standard library only."""
from itertools import combinations
from check_arms import components_injective

def block(d):
    if d==1: return [(0,1)]
    h=1<<(d-1)
    small=block(d-1)
    return small+[(u+h,v+h) for u,v in small]+[(0,h),(h-1,2*h-1)]

def valid(n,E):
    # Each nonconstant two-colouring defines its finest possible grid.
    for mask in range(1,1<<(len(E)-1)):
        lab=[]
        for col in (0,1):
            comp=list(range(n))
            for j,(u,v) in enumerate(E):
                if mask>>j&1==col:
                    a,b=comp[u],comp[v]
                    comp=[a if x==b else x for x in comp]
            lab.append(comp)
        x,y=lab
        values=set(zip(x,y))
        if len(values)!=n: continue
        if x[0]==x[-1] or y[0]==y[-1] or (x[0],y[-1]) not in values or (x[-1],y[0]) not in values:
            return False
    return True

def check():
    for d in range(1,14):
        E=block(d); n=1<<d
        assert len(set(E))==len(E)==3*(n//2)-2
        assert all(0<=u<v<n and (u^v).bit_count()==1 for u,v in E)
        assert len({u for u,v in E})==len({v for u,v in E})==n-1
        if d<=3: assert valid(n,E)
    for k in range(3,18):
        a,b=k//2,(k-1)//2
        n=2**a+2**b-1
        def right(v): return v+2**a-1 if v else 0
        E=block(a)+[(right(x),right(y)) for x,y in block(b)]+[(2**a-1,n-1)]
        assert 2*len(E)==3*(n-1)
        if k<=6:
            assert not any(components_injective(n,E,m) for m in range(1,1<<(len(E)-1)))
        print(k,n,len(E))
    # Exhaust all subgraphs of Q_3 containing the six pole edges.
    pole=[]; middle=[]
    for u in range(8):
        for j in range(3):
            v=u^(1<<j)
            if u<v: (pole if u==0 or v==7 else middle).append((u,v))
    counts=[sum(valid(8,pole+list(S)) for S in combinations(middle,i)) for i in range(7)]
    print('valid by number of middle edges',counts)
    assert counts==[0,0,0,0,3,6,1]

if __name__=='__main__':
    check()
