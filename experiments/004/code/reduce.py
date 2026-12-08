# Lambda for exponent-12 groups: I = order-2, T = order-3, F = order-4 cyclic subgroups;
# order-6 cyclic <-> commuting pair (i,t); order-12 cyclic <-> pair (f,t).
import sys
from collections import Counter
from analyze import load
gs={g[1]:g[2] for g in load('split/o288.txt') if g[1] in (610,621)}
def struct(seqs):
    subs={frozenset(s):len(s) for s in seqs}
    by={k:[C for C,l in subs.items() if l==k] for k in (2,3,4,6,12)}
    I,T,F=by[2],by[3],by[4]
    R6=[(I.index(next(i for i in I if i<=C)),T.index(next(t for t in T if t<=C))) for C in by[6]]
    sq=[I.index(next(i for i in I if i<=f)) for f in F]
    R12=[(F.index(next(f for f in F if f<=C)),T.index(next(t for t in T if t<=C))) for C in by[12]]
    return I,T,F,R6,sq,R12
for gid in (610,621):
    I,T,F,R6,sq,R12=struct(gs[gid])
    print('== group',gid)
    print(' T-degree in R6 (#involution subgroups commuting):',sorted(Counter(t for i,t in R6).values()))
    print(' involution T-neighbourhoods:',sorted(Counter(tuple(sorted(t for i2,t in R6 if i2==i)) for i in range(len(I))).items()))
    print(' #order-4 cyclic squaring to each involution:',sorted(Counter(sq).items()))
    for t in range(len(T)):
        Ft=[f for f,t2 in R12 if t2==t]; It=sorted({i for i,t2 in R6 if t2==t})
        print(f'  t{t}: commuting involutions {It}; order-4 f with (f,t) in R12: squares {sorted(sq[f] for f in Ft)}')
