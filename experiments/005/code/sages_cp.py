# CP-SAT model (independent of sages.py): python sages_cp.py S n E|L timelimit
import sys, itertools
from ortools.sat.python import cp_model
S,n,ver,tl=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],float(sys.argv[4])
rows=list(itertools.permutations(range(S)))
def view(row,i):
    v=(row[i],row[i-1] if i>0 else None,row[i+1] if i<S-1 else None)
    return v+((i,) if ver=='L' else ())
views=sorted({view(r,i) for r in rows for i in range(S)},key=str)
m=cp_model.CpModel()
b={(v,s):m.NewBoolVar('') for v in views for s in range(n)}
for v in views: m.AddExactlyOne(b[v,s] for s in range(n))
code={}
for r in rows:
    cnt=[sum(b[view(r,i),s] for i in range(S)) for s in range(n-1)]
    c=m.NewIntVar(0,(S+1)**(n-1),'')
    m.Add(c==sum(cnt[s]*(S+1)**s for s in range(n-1))); code[r]=c
groups={}
for r in rows:
    for i in range(S): groups.setdefault(view(r,i),[]).append(r)
for g in groups.values(): m.AddAllDifferent([code[r] for r in g])
v0=view(next(r for r in rows if r[0]==0 and r[1]==1),0); m.Add(b[v0,0]==1)
sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=tl; sol.parameters.num_workers=12
st=sol.Solve(m); print(S,n,ver,sol.StatusName(st),f'{sol.WallTime():.1f}s',flush=True)
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    prot={v:next(s for s in range(n) if sol.Value(b[v,s])) for v in views}
    ok=all(len({tuple(sorted(prot[view(r,i)] for i in range(S))) for r in g})==len(g) for g in groups.values())
    print('verified' if ok else 'VERIFY FAILED')
    with open(f'protocol_{S}R{n}{ver}_cp.txt','w') as f:
        for v in views: f.write(f'{v} {prot[v]}\n')
