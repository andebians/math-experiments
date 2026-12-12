"""Exhaustive small tests of the two-terminal obstructions. Python 3.10+."""
from itertools import combinations, product
from collections import Counter
from math import comb

def edges(d,S):
    return [(x,x|1<<i) for x in S for i in range(d) if not x>>i&1 and x|1<<i in S]

def arms(d):
    top=(1<<d)-1
    for bits in range(1<<(top-1)):
        S={0,top}|{x for x in range(1,top) if bits>>(x-1)&1}
        seen={0}
        for _ in S:
            for u,v in edges(d,S):
                if u in seen or v in seen: seen.update((u,v))
        if seen==S: yield S

def classify(S):
    t=max(S)
    return min((i in S)+((t^i) in S) for i in range(1,t))

def components_injective(n,E,mask):
    labels=[]
    for colour in (0,1):
        c=list(range(n))
        for i,(u,v) in enumerate(E):
            if (mask>>i)&1==colour:
                a,b=c[u],c[v]
                c=[a if x==b else x for x in c]
        labels.append(c)
    return len(set(zip(*labels)))==n

def prime(arms_list):
    E=[]; n=2
    for S in arms_list:
        t=max(S)
        lab={0:0,t:1}
        for x in sorted(S-{0,t}):
            lab[x]=n
            n+=1
        E.extend((lab[x],lab[y]) for x,y in edges(t.bit_length(),S))
    for mask in range(1,1<<(len(E)-1)):
        if components_injective(n,E,mask): return False
    return True

def main():
    total=Counter()
    small=[]
    for d in (2,3):
        for S in arms(d):
            t=max(S); role=classify(S)
            assert len(S)>=2+role*(2**(d-1)-1)
            for red in range(1,t):
                def loc(x):
                    a=x&red
                    return (0 if a==red else a, x&(t^red))
                assert (len(set(map(loc,S)))<len(S))==any((x&red)==0 and x|red in S for x in S)
            total[d,role]+=1
            if len(edges(d,S))<=6: small.append(S)
    print('connected arms by dimension and type',sorted(total.items()))
    candidates=Counter()
    for A,B in combinations(small,2):
        roles=[classify(A),classify(B)]
        if sum(roles)>=3: continue
        assert not prime([A,B])
        candidates[2]+=1
    two=list(arms(2))
    for A,B,C in product(two,two,small):
        roles=list(map(classify,(A,B,C)))
        if sum(roles)>=3: continue
        assert not prime([A,B,C])
        candidates[3]+=1
    print('excluded by type and checked by edge colourings',sorted(candidates.items()))
    for k in range(4,101):
        best=2**(k//2)+2**((k+1)//2-1)-1
        assert best<=min(2**(a-1)+2**(k-a)-1 for a in range(2,k//2+1))
        assert best==min(2**a+2**(k-a-1)-1 for a in range(2,k//2+1))
    print('integer optimisation checked through 100')
if __name__=='__main__':
    main()

def wedge(k):
    # Two cubes sharing the origin, plus the edge joining their far corners.
    a,b=k//2,(k-1)//2
    x=(1<<a)-1
    y=((1<<b)-1)<<a
    cube_a=set(range(x+1))
    cube_b={j<<a for j in range(1<<b)}
    E=edges(a,cube_a)+edges(a+b,cube_b)+[(x,y)]
    V=sorted(cube_a|cube_b)
    assert len(V)==2**a+2**b-1
    B=2*len(E)+1
    val={u:sum(B**i for i in range(a+b) if u>>i&1) for u in V}
    assert len(set(val.values()))==len(V)
    assert len(set(abs(val[u]-val[v]) for u,v in E))==k
    if k<=6:
        assert prime(len_arms(k))
    # For every nonconstant colouring of directions, use colour symmetry
    # to take the chord as red. The blue projections of x and y collide.
    for blue in range(1,1<<(k-1)):
        u,v=x&blue,y&blue
        assert u!=v and u in V and v in V
        assert not ((x^u)|(y^v))&blue
    # Middle subset differences cannot form a triangle.
    d=k-1
    middle=[j for j in range(1,d+1) if d<3*j<=2*d]
    assert all(i+j not in middle for i in middle for j in middle)
    assert 4*sum(comb(d,j) for j in middle)<=len(V)**2

def len_arms(k):
    a,b=k//2,(k-1)//2
    return [set(range(1<<a)),set(range(1<<b))|{(1<<(b+1))-1}]

if __name__=='__main__':
    for k in range(3,17):
        wedge(k)
    print('wedge checks passed through k=16')
