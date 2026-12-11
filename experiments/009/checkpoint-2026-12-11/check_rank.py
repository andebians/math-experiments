"""Small exact tests of the counting lemma in 009_rank.md. Python 3.10+."""
from itertools import combinations, product
from math import comb

def count(w,j):
    return sum(comb(w,i) for i in range(min(j,w)+1))

def test_affine(k):
    # Three arms. Signed incidence of the two linking cycles in direction space.
    lens=(k//2,(k+1)//2,(k+1)//2)
    cols=[(1,1)]*lens[0]+[(-1,0)]*lens[1]+[(0,-1)]*lens[2]
    h=len(cols)
    nodes=[0,(1<<lens[0])-1]
    for i,length in enumerate(lens):
        nodes.extend(a<<sum(lens[:i]) for a in range(1,1<<(length-1)))
    # A potential difference is represented by a vector of 0, +/-1.
    # Each nonzero cycle vector uses two entire arms or more, so each
    # candidate pair with disjoint supports already covers >= k directions.
    full=(1<<h)-1
    union=0
    peak=0
    for u,v in combinations(nodes,2):
        delta=[((v>>i)&1)-((u>>i)&1) for i in range(h)]
        # Possible zeros are on lines x=c, y=c, x+y=c with c in {-1,0,1}.
        # Every intersection lies in [-2,2]^2. One-line and generic patterns
        # have representatives in [-4,4]^2.
        masks={sum(1<<i for i,(a,b) in enumerate(cols) if delta[i]+a*x+b*y)
               for x,y in product(range(-4,5),repeat=2)}
        assert 0 not in masks
        hit=0
        for p,q in product(masks,repeat=2):
            if p&q: continue
            assert (p|q).bit_count()>=k
            free=full^(p|q)
            z=free
            while True:
                hit|=1<<(p|z)
                if not z: break
                z=(z-1)&free
        peak=max(peak,hit.bit_count())
        union|=hit
    assert union.bit_count()==(1<<h)-2
    limit=count(k-2,2)<<(h-k+2)
    assert peak<=limit
    print(k,len(nodes),h,peak,limit,union.bit_count())

if __name__=='__main__':
    for w in range(1,100):
        for j in range(1,w+1):
            assert count(w,j)==count(w-1,j)+count(w-1,j-1)
    print('k vertices frames peak bound nonconstant_colourings')
    for k in range(3,9):
        test_affine(k)
