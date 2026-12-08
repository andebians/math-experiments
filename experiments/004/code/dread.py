# write full Lambda (strict inclusion digraph, coloured by order) for dreadnaut; colours ordered by order value
import sys
from analyze import load
n,i,f,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4]
seqs=next(g[2] for g in load(f) if g[0]==n and g[1]==i)
subs={frozenset(s) for s in seqs}; L=sorted(subs,key=lambda C:(len(C),sorted(C)))
ws=sorted({len(C) for C in L})
with open(out,'w') as fh:
    fh.write(f'd n={len(L)} g\n')
    for a,A in enumerate(L):
        fh.write(' '.join(str(b) for b,B in enumerate(L) if B<A)+';\n')
    parts=['|'.join([] )]
    cells=[','.join(str(k) for k,C in enumerate(L) if len(C)==w) for w in ws]
    fh.write('f=['+'|'.join(cells)+']\n')
    fh.write('c x b\n')
