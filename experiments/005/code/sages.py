# SAT model for Khovanova-Knop "Sages and their anonymous slips" (arXiv:2610.33032), row version.
# usage: python sages.py S n [E|L] [cnf_out]
import sys, itertools
from pysat.solvers import Cadical153
S=int(sys.argv[1]); n=int(sys.argv[2]); ver=sys.argv[3] if len(sys.argv)>3 else 'E'
cnf_out=sys.argv[4] if len(sys.argv)>4 else None
rows=list(itertools.permutations(range(S)))
def view(row,i):
    L=row[i-1] if i>0 else None; R=row[i+1] if i<S-1 else None
    v=(row[i],L,R)
    return v+((i,) if ver=='L' else ())
nv=[0]; clauses=[]
def new(): nv[0]+=1; return nv[0]
Y={}
def y(v,s):
    if (v,s) not in Y: Y[(v,s)]=new()
    return Y[(v,s)]
views=sorted({view(r,i) for r in rows for i in range(S)},key=str)
for v in views:
    clauses.append([y(v,s) for s in range(n)])
    for a,b in itertools.combinations(range(n),2): clauses.append([-y(v,a),-y(v,b)])
# count equality vars e[r,s,k]
E={}
for r in rows:
    for s in range(n-1):   # last symbol count is implied
        lits=[y(view(r,i),s) for i in range(S)]
        ev=[new() for k in range(S+1)]; E[(r,s)]=ev
        for pat in itertools.product([0,1],repeat=S):
            k=sum(pat); base=[(-l if p else l) for l,p in zip(lits,pat)]
            clauses.append(base+[ev[k]])
            for j in range(S+1):
                if j!=k: clauses.append(base+[-ev[j]])
# conflicts: same (sage,view) in both rows -> different multisets
groups={}
for r in rows:
    for i in range(S): groups.setdefault(view(r,i),[]).append(r)
pairs=set()
for g in groups.values():
    for a,b in itertools.combinations(sorted(g),2): pairs.add((a,b))
msets=[c for c in itertools.product(range(S+1),repeat=n-1) if sum(c)<=S]
for a,b in pairs:
    for c in msets:
        clauses.append([-E[(a,s)][c[s]] for s in range(n-1)]+[-E[(b,s)][c[s]] for s in range(n-1)])
# symmetry breaking (only safe one): symbol permutation -> view of sage 0 at left end with right neighbour 1 gets symbol 0
v0=view(next(r for r in rows if r[0]==0 and r[1]==1),0)
clauses.append([y(v0,0)])
print(f'S={S} n={n} ver={ver} views={len(views)} pairs={len(pairs)} vars={nv[0]} clauses={len(clauses)}',flush=True)
if cnf_out:
    with open(cnf_out,'w') as f:
        f.write(f'p cnf {nv[0]} {len(clauses)}\n')
        for c in clauses: f.write(' '.join(map(str,c))+' 0\n')
with Cadical153(bootstrap_with=clauses) as sol:
    res=sol.solve(); print('SAT' if res else 'UNSAT',flush=True)
    if res:
        m=set(l for l in sol.get_model() if l>0)
        prot={v:next(s for s in range(n) if y(v,s) in m) for v in views}
        # independent verification
        from collections import Counter
        ok=True
        for v,g in groups.items():
            ms=[tuple(sorted(prot[view(r,i)] for i in range(S))) for r in g]
            if len(set(ms))!=len(ms): ok=False
        print('verified' if ok else 'VERIFY FAILED')
        import json; json.dump({str(k):v for k,v in prot.items()},open(f'protocol_{S}R{n}{ver}.json','w'),indent=0)
