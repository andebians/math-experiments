import sys, subprocess
from analyze import load
n=int(sys.argv[1]); f=sys.argv[2]; ids=list(map(int,sys.argv[3:]))
gs={g[1]:g[2] for g in load(f) if g[0]==n and g[1] in ids}
def dre(seqs):
    subs={frozenset(s) for s in seqs}; L=sorted(subs,key=lambda C:(len(C),sorted(C)))
    ws=sorted({len(C) for C in L}); lines=[f'd n={len(L)} g']
    for a,A in enumerate(L): lines.append(' '.join(str(b) for b,B in enumerate(L) if B<A)+';')
    lines[-1]=lines[-1][:-1]+'.'
    lines.append('f=['+'|'.join(','.join(str(k) for k,C in enumerate(L) if len(C)==w) for w in ws)+']')
    lines+=['c x z','q']
    out=subprocess.run(['dreadnaut'],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout
    return [l for l in out.splitlines() if l.startswith('[')][-1], tuple((w,sum(len(C)==w for C in L)) for w in ws)
for i in ids: print(n,i,*dre(gs[i]))
