# control: relabel group 610's elements randomly; dreadnaut hash must be unchanged
import random, subprocess
from analyze import load
seqs=next(g[2] for g in load('split/o288.txt') if g[1]==610)
def dre(seqs):
    subs={frozenset(s) for s in seqs}; L=sorted(subs,key=lambda C:(len(C),sorted(C)))
    ws=sorted({len(C) for C in L}); lines=[f'd n={len(L)} g']
    for a,A in enumerate(L): lines.append(' '.join(str(b) for b,B in enumerate(L) if B<A)+';')
    lines[-1]=lines[-1][:-1]+'.'
    lines.append('f=['+'|'.join(','.join(str(k) for k,C in enumerate(L) if len(C)==w) for w in ws)+']')
    lines+=['c x z','q']
    out=subprocess.run(['dreadnaut'],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout
    return [l for l in out.splitlines() if l.startswith('[')][-1]
base=dre(seqs); print('610 original:',base)
random.seed(3)
for k in range(3):
    p=list(range(288)); random.shuffle(p)
    print('610 relabelled:',dre([[p[x] for x in s] for s in seqs]))
