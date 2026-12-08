"""Explicit isomorphisms of power-map functional graphs Gamma_t(G) -> Gamma_t(H), t = 0..e-1.
Writes bijections (1-based positions in AsSSortedList) for independent checking in GAP."""
import sys, math, json
from collections import defaultdict
from analyze import load
def canon_order(f):
    n=len(f); state=[0]*n; oncyc=[False]*n
    for s in range(n):
        path=[]; x=s
        while state[x]==0: state[x]=1; path.append(x); x=f[x]
        if state[x]==1:
            for y in path[path.index(x):]: oncyc[y]=True
        for y in path: state[y]=2
    pre=defaultdict(list)
    for x in range(n):
        if not oncyc[x]: pre[f[x]].append(x)
    memo={}
    def code(x):
        if x not in memo: memo[x]='('+''.join(sorted(code(c) for c in pre[x]))+')'
        return memo[x]
    def emit(x,out):   # node then children in canonical order
        out.append(x)
        for c in sorted(pre[x],key=code): emit(c,out)
    sys.setrecursionlimit(10000)
    seen=[False]*n; comps=[]
    for s in range(n):
        if oncyc[s] and not seen[s]:
            cyc=[]; x=s
            while not seen[x]: seen[x]=True; cyc.append(x); x=f[x]
            m=len(cyc); best=min(range(m),key=lambda i:'|'.join(code(cyc[(i+k)%m]) for k in range(m)))
            rot=[cyc[(best+k)%m] for k in range(m)]
            key='|'.join(code(y) for y in rot); out=[]
            for y in rot: emit(y,out)
            comps.append((key,out))
    comps.sort(key=lambda c:c[0])
    return [c[0] for c in comps],[x for c in comps for x in c[1]]
n,i,j=map(int,sys.argv[1:4]); fn=sys.argv[4]
gs={g[1]:g[2] for g in load(fn) if g[0]==n and g[1] in (i,j)}
e=1
for s in gs[i]: e=e*len(s)//math.gcd(e,len(s))
bij={}
for t in range(e):
    fG=[s[t%len(s)] for s in gs[i]]; fH=[s[t%len(s)] for s in gs[j]]
    kG,oG=canon_order(fG); kH,oH=canon_order(fH)
    assert kG==kH, f'Gamma_{t} not isomorphic'
    phi=[None]*n
    for a,b in zip(oG,oH): phi[a]=b
    assert sorted(phi)==list(range(n)) and all(phi[fG[x]]==fH[phi[x]] for x in range(n))
    bij[t]=[p+1 for p in phi]
json.dump({'n':n,'G':i,'H':j,'exponent':e,'bijections':bij},open(f'cert_{n}_{i}_{j}.json','w'))
with open(f'cert_{n}_{i}_{j}.g','w') as fh:
    fh.write(f'CertN:={n}; CertG:={i}; CertH:={j}; CertE:={e};\nCertBij:=[\n')
    fh.write(',\n'.join('['+','.join(map(str,bij[t]))+']' for t in range(e))+'];\n')
print(f'order {n}: explicit isomorphisms Gamma_t(SmallGroup({n},{i})) -> Gamma_t(SmallGroup({n},{j})) for t=0..{e-1}: built and self-checked')
