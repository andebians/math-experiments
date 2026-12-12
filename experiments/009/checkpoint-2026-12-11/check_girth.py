"""Test the forest lift on small simple quotients. No third-party packages."""
from itertools import combinations, product

def labels(n,edges):
    a=list(range(n))
    for x,y in edges:
        p,q=a[x],a[y]
        a=[p if j==q else j for j in a]
    return a

def separated(n,r,b):
    return len(set(zip(labels(n,r),labels(n,b))))==n

def forest(n,e):
    return n-len(set(labels(n,e)))==len(e)

def check():
    tested=0
    n=4
    pairs=list(combinations(range(n),2))
    for state in product(range(3),repeat=len(pairs)):
        red=[p for p,v in zip(pairs,state) if v==1]
        blue=[p for p,v in zip(pairs,state) if v==2]
        if not red or not blue or not forest(n,red) or not separated(n,red,blue):
            continue
        # Split every quotient vertex into two vertices with a blue link.
        # Blue external endpoints are irrelevant once the fibre is blue.
        inner=[(2*i,2*i+1) for i in range(n)]
        for bits in product(range(4),repeat=len(red)):
            R=[(2*u+(a&1),2*v+(a>>1)) for (u,v),a in zip(red,bits)]
            B=inner+[(2*u,2*v) for u,v in blue]
            assert separated(2*n,R,B)
            tested+=1
    print('lifted colourings',tested)
    for v in range(1,501):
        e=min(v*(v-1)//2,(3*v-1)//2)
        assert 6*v-4*e-1>=0 and e<=2*(v-1)
    for g in range(37,301):
        r=g//2
        bound=(3 if g%2 else 2)*2**r-2
        assert bound**2>=2**g
    print('arithmetic checks passed')
if __name__=='__main__':
    check()
