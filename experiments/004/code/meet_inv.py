import sys, itertools
from collections import Counter
from analyze import load
n,i,j=map(int,sys.argv[1:4]); f=sys.argv[4]
gs={g[1]:g[2] for g in load(f) if g[0]==n and g[1] in (i,j)}
def inv(seqs,k):
    subs={frozenset(s) for s in seqs}
    mx=[C for C in subs if not any(C<D for D in subs)]
    out=Counter()
    for T in itertools.combinations(mx,k):
        I=frozenset.intersection(*T)
        out[(tuple(sorted(len(C) for C in T)),len(I))]+=1
    return out, Counter(len(C) for C in mx)
for k in (1,2,3):
    a,ma=inv(gs[i],k); b,mb=inv(gs[j],k)
    print(f'k={k}: maximal cyclic orders G {sorted(ma.items())} H {sorted(mb.items())}; invariant equal: {a==b}',flush=True)
    if a!=b:
        for key in sorted(set(a)|set(b)):
            if a[key]!=b[key]: print('   ',key,'G:',a[key],'H:',b[key])
        break
