import itertools,math
from collections import Counter
# Theorem 4(a): m subsets of [k] pairwise incomparable possible iff m<=C(k,k//2); checked by max antichain search, k<=4
def maxanti(k):
    S=list(range(2**k));best=0
    def rec(i,cur):
        nonlocal best
        best=max(best,len(cur))
        if i==len(S) or len(cur)+len(S)-i<=best:return
        x=S[i]
        if all(x&y!=x and x&y!=y for y in cur):rec(i+1,cur+[x])
        rec(i+1,cur)
    rec(0,[]);return best
print("max antichain",[(k,maxanti(k),math.comb(k,k//2)) for k in range(1,5)])
# three cyclic monoids, k=2: all signature triples
sub=lambda a,b:a&b==a
print("3-cycle covering:",all(sub(a,b) or sub(b,c) or sub(c,a) for a,b,c in itertools.product(range(4),repeat=3)),
      "| two of the three suffice:",all(sub(a,b) or sub(b,c) for a,b,c in itertools.product(range(4),repeat=3)))
# Section 6 control of order 5832
XG=[(0,0,1)]*3+[(1,0,1),(0,1,1),(1,1,1)];XH=[(1,0,0)]*2+[(0,1,0)]*2+[(0,0,1)]*2
def grp(C):
    dot=lambda c,b:sum(x*y for x,y in zip(c,b))%2
    els=[(v,b) for b in itertools.product(range(2),repeat=3) for v in itertools.product(range(3),repeat=6)]
    def mul(x,y):return (tuple((a+(-1)**dot(c,x[1])*d)%3 for a,d,c in zip(x[0],y[0],C)),tuple((a+b)%2 for a,b in zip(x[1],y[1])))
    e=((0,)*6,(0,)*3);sp=Counter();ind=Counter();order={}
    for g in els:
        s=mul(g,g);ind[s]+=1
        n=1;h=g
        while h!=e:h=mul(h,g);n+=1
        sp[n]+=1;order[g]=n
    return dict(sorted(sp.items())),{o:sorted(Counter(ind[g] for g in els if order[g]==o).items()) for o in(1,2,3,6)}
a,b=grp(XG),grp(XH);print("spectra",a[0],b[0]);print("P2 indegrees order 3:",a[1][3],b[1][3]);print("P2 indegrees order 1:",a[1][1],b[1][1])
