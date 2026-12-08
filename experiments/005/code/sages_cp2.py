# CP-SAT with lex-leader symmetry breaking over (sage relabelling x row reversal) x symbol permutations.
# python sages_cp2.py S n E timelimit workers [lexlen]
import sys, itertools
from ortools.sat.python import cp_model
S,n,ver,tl,W=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],float(sys.argv[4]),int(sys.argv[5])
LL=int(sys.argv[6]) if len(sys.argv)>6 else 10**9
assert ver=='E'
rows=list(itertools.permutations(range(S)))
def view(row,i): return (row[i],row[i-1] if i>0 else None,row[i+1] if i<S-1 else None)
views=sorted({view(r,i) for r in rows for i in range(S)},key=lambda v:(v[1] is not None and v[2] is not None, str(v)))
idx={v:k for k,v in enumerate(views)}
m=cp_model.CpModel()
b={(v,s):m.new_bool_var('') for v in views for s in range(n)}
for v in views: m.add_exactly_one(b[v,s] for s in range(n))
code={}
for r in rows:
    c=m.new_int_var(0,(S+1)**(n-1),'')
    m.add(c==sum(sum(b[view(r,i),s] for i in range(S))*(S+1)**s for s in range(n-1))); code[r]=c
groups={}
for r in rows:
    for i in range(S): groups.setdefault(view(r,i),[]).append(r)
for g in groups.values(): m.add_all_different([code[r] for r in g])
def mp(p,rev,v):
    x,L,R=v; f=lambda a: None if a is None else p[a]
    return (f(x),f(R),f(L)) if rev else (f(x),f(L),f(R))
fv=[sum(s*b[v,s] for s in range(1,n)) for v in views]
ncons=0
for p in itertools.permutations(range(S)):
    for rev in (0,1):
        for sg in itertools.permutations(range(n)):
            if p==tuple(range(S)) and not rev and sg==tuple(range(n)): continue
            # y_k = sg( f(g(view_k)) ) ; require f <=lex y   (valid lex-leader for the group)
            ys=[sum(sg[s]*b[mp(p,rev,v),s] for s in range(n)) for v in views]
            eq=None; L=min(LL,len(views))
            for k in range(L):
                if eq is None: m.add(fv[k]<=ys[k])
                else: m.add(fv[k]<=ys[k]).only_enforce_if(eq)
                if k<L-1:
                    e2=m.new_bool_var('')
                    same=m.new_bool_var(''); m.add(fv[k]==ys[k]).only_enforce_if(same); m.add(fv[k]!=ys[k]).only_enforce_if(~same)
                    if eq is None: m.add(e2==same)
                    else: m.add_bool_and([eq,same]).only_enforce_if(e2); m.add_bool_or([~eq,~same]).only_enforce_if(~e2)
                    eq=e2
            ncons+=1
print('lex constraints',ncons,flush=True)
sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=tl; sol.parameters.num_workers=W
st=sol.solve(m); print(S,n,ver,sol.status_name(st),f'{sol.wall_time:.1f}s',flush=True)
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    prot={v:next(s for s in range(n) if sol.value(b[v,s])) for v in views}
    ok=all(len({tuple(sorted(prot[view(r,i)] for i in range(S))) for r in g})==len(g) for g in groups.values())
    print('verified' if ok else 'VERIFY FAILED')
    with open(f'protocol_{S}R{n}{ver}_cp2.txt','w') as f:
        for v in views: f.write(f'{v} {prot[v]}\n')
