"""Exact counts for the split-colouring lemma. Python 3.10+, no dependencies."""
from itertools import combinations, product
from math import comb, prod
from fractions import Fraction as F

def test(arms):
    # Coordinates of a path potential, modulo translating a whole arm.
    # The potential of t can be represented by a full first arm.
    widths=[(1<<a)-1 for a in arms]
    labels=[(0,)*len(arms),(widths[0],)+(0,)*(len(arms)-1)]
    for i,a in enumerate(arms):
        for m in range(1,1<<(a-1)):
            labels.append(tuple(m if i==j else 0 for j in range(len(arms))))
    # For each pair compute the admissible red subsets, using the affine
    # equations on arm deltas, with no path search or prescribed witness.
    masks=[range(1,w) for w in widths]
    total=prod(map(len,masks))
    hits=set()
    peak=0
    for u,v in combinations(labels,2):
        options=[]
        for a,r,s in zip(arms,u,v):
            delta=tuple(((s>>j)&1)-((r>>j)&1) for j in range(a))
            # x=delta+alpha, y=delta+beta. Red forces y=0, blue x=0.
            opts=[]
            for m in range(1,(1<<a)-1):
                blue={-z for j,z in enumerate(delta) if not (m>>j&1)}
                red={-z for j,z in enumerate(delta) if m>>j&1}
                if len(red)==len(blue)==1:
                    opts.append((m,blue.pop(),red.pop()))
            options.append(opts)
        count=0
        for choice in product(*options):
            palette,alpha,beta=zip(*choice)
            if sum(alpha) or sum(beta): continue
            active=[j for j,(x,y) in enumerate(zip(alpha,beta)) if x!=y]
            assert len(active)>=2
            hits.add(palette)
            count+=1
        peak=max(peak,count)
    assert len(hits)==total
    a,b=sorted(arms)[:2]
    bound=F(2,((1<<a)-2)*((1<<b)-2))
    assert F(peak,total)<=bound
    assert comb(len(labels),2)*bound>=1
    print(arms,len(labels),len(hits),F(peak,total),bound)

if __name__=='__main__':
    for case in [(2,2,2),(2,3,3),(3,3,3),(3,4,4),(4,4,4),(3,3,3,3),(2,2,3,3,3)]:
        test(case)
