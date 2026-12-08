import sys
from collections import Counter
from analyze import load
n,i,j=map(int,sys.argv[1:4]); f=sys.argv[4]
gs={g[1]:g[2] for g in load(f) if g[0]==n and g[1] in (i,j)}
def prof(seqs):
    subs={frozenset(s) for s in seqs}; mx=[C for C in subs if not any(C<D for D in subs)]
    res={}
    # profile of each small cyclic subgroup X: multiset of orders of maximal cyclic subgroups containing X
    res['P1']=Counter((len(X),tuple(sorted(Counter(len(M) for M in mx if X<=M).items()))) for X in subs)
    # profile 2: for X, multiset over cyclic Y>X of (|Y|, number of maximal cyclic containing Y)
    res['P2']=Counter((len(X),tuple(sorted(Counter((len(Y),sum(Y<=M for M in mx)) for Y in subs if X<Y).items()))) for X in subs)
    # profile 3: for pairs of distinct order-2 subgroups: number of cyclic subgroups containing both? (0 always) -> use: product-closure size
    inv2=[X for X in subs if len(X)==2]
    def ov(X,Y): return tuple(sorted(Counter(len(M) for M in mx if X<=M and Y<=M).items()))
    res['P3']=Counter(len(X) for X in subs)
    return res
a,b=prof(gs[i]),prof(gs[j])
for k in a:
    eq=a[k]==b[k]; print(k,'equal' if eq else 'DIFFERENT')
    if not eq:
        for key in sorted(set(a[k])|set(b[k]),key=str):
            if a[k][key]!=b[k][key]: print('   ',key,'G:',a[k][key],'H:',b[k][key])
