"""Lazy search for G ~5 H with G !~2 H.  ~2 decided via P2=P3 (Thm 1.7, arXiv:2609.20516): nauty certificate of Lambda.
Within each ~6 class (same order multiset), refine the partition by functional-graph canonical form of x->x^t,
t = 0..e-1, only while some block still contains two groups with different Lambda."""
import sys, time, math
from collections import defaultdict
from analyze import load, lam_cert, fg_canon
groups=[]
for fn in sys.argv[1:]: groups+=load(fn)
by_n=defaultdict(list)
for g in groups: by_n[g[0]].append(g)
hits=[]; T0=time.time(); stats=defaultdict(int)
for n,gs in sorted(by_n.items()):
    t0=time.time()
    om=defaultdict(list)
    for g in gs: om[tuple(sorted(len(s) for s in g[2]))].append(g)
    for key,cls in om.items():
        cert={g[1]:lam_cert(g[2]) for g in cls}
        stats['om_classes']+=1; stats['groups']+=len(cls)
        if len(set(cert.values()))==1: stats['om_classes_single_Lambda']+=1; continue
        stats['om_classes_multi_Lambda']+=1
        e=1
        for L in key: e=e*L//math.gcd(e,L)
        blocks=[cls]
        for t in range(e):
            nb=[]
            for B in blocks:
                if len({cert[g[1]] for g in B})<2: continue
                sub=defaultdict(list)
                for g in B: sub[fg_canon([s[t%len(s)] for s in g[2]])].append(g)
                nb+= [b for b in sub.values() if len(b)>1]
            blocks=nb
            if not blocks: stats['separated_by_t<=%d'%t]+=1; break
        for B in blocks:
            if len({cert[g[1]] for g in B})>1:
                ids=[(g[1],hash(cert[g[1]])%10**6) for g in B]
                hits.append((n,ids)); print('HIT order',n,'groups (id, Lambda-class):',ids,flush=True)
    print(f'order {n}: {len(gs)} candidate groups, {time.time()-t0:.1f}s',flush=True)
print(dict(stats)); print('done',f'{time.time()-T0:.0f}s','hits',hits)
