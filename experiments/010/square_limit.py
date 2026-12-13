"""Exact support counts for the two exponent-42 groups in diagonal.md."""
from itertools import product
from collections import Counter

A = ('001','001','001','010','011','100','112')
B = ('001','001','010','010','011','100','100')


def counts(forms):
    lines = [u for u in product(range(3),repeat=3)
             if next((i for i in u if i),0)==1]
    fixed = [{j for j,v in enumerate(forms)
              if sum(int(x)*y for x,y in zip(v,u))%3==0} for u in lines]
    sizes = sorted(map(len,fixed))
    # Each nonzero u over a line has 7^(7-f) occupied targets.
    fourteenth = Counter({2*7**7:1})
    for f in sizes:
        fourteenth[2*7**f] += 2*7**(7-f)
    assert sum(k*v for k,v in fourteenth.items()) == 2*27*7**7
    third = Counter()
    for mask in product((0,1),repeat=7):
        support = {i for i,b in enumerate(mask) if b}
        fibres = 1+2*sum(7**(7-len(J)) for J in fixed if support <= J)
        third[fibres] += 6**len(support)
    assert sum(third.values()) == 7**7
    assert sum(a*b for a,b in third.items()) == 27*7**7
    n3 = 2*sum(7**(7-f) for f in sizes)
    n7 = 7**7-1
    n21 = 27*7**7-1-n3-n7
    assert n3%2 == n7%3 == n21%6 == 0
    return sizes,fourteenth,(1,n3//2,n7//3,n21//6),third


if __name__=='__main__':
    a,h,cycles,r = counts(A)
    b,k,other,s = counts(B)
    assert a==b and h==k and cycles==other
    assert max(r)==max(s)==3939111
    assert r[99]==16452 and s[99]==16704
    print(2*27*7**7,a,cycles,'targets with 99 cube roots',2*r[99],2*s[99])
