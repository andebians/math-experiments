import itertools,subprocess,math,re
def certs(graphs):
    """graphs: list of (n, edges, colourlist). Returns nauty canonical hashes (different hash => non-isomorphic)."""
    out=[]
    inp=["As -a -m c\n"]
    for n,E,col in graphs:
        adj=[[] for _ in range(n)]
        for a,b in E: adj[a].append(b)
        inp.append(f"n={n} g "+";".join(" ".join(map(str,a)) for a in adj)+".\n")
        cells={}
        for v,c in enumerate(col): cells.setdefault(c,[]).append(v)
        inp.append("f=["+"|".join(",".join(map(str,cells[c])) for c in sorted(cells))+"]\n")
        inp.append("x z\n")
    inp.append("q\n")
    r=subprocess.run(["dreadnaut"],input="".join(inp),capture_output=True,text=True)
    h=re.findall(r"\[[NS]?[0-9a-f]+ [0-9a-f]+ [0-9a-f]+\]",r.stdout)
    assert len(h)==len(graphs),(len(h),len(graphs),r.stdout[:500],r.stderr[:500])
    # colour-class sizes are part of the invariant
    return [(n,tuple(sorted((c,col.count(c)) for c in set(col))),x) for x,(n,E,col) in zip(h,graphs)]
class Sys:
    """forests[i]: list of (height,parent index or None); edges between nodes (i,a),(j,b) of different primes, downward closed."""
    def __init__(s,primes,forests,edges):
        s.p=primes;s.f=forests
        s.E={frozenset(e) for e in edges}
        s.nodes=[(i,a) for i,f in enumerate(forests) for a in range(len(f))]
        s.cliques=[()]
        for i,f in enumerate(forests):
            s.cliques+= [c+((i,a),) for c in s.cliques for a in range(len(f)) if all(frozenset((x,(i,a))) in s.E for x in c)]
        s.X=[]
        for c in s.cliques:
            rs=[[u for u in range(1,primes[i]**forests[i][a][0]) if u%primes[i]] for i,a in c]
            for r in itertools.product(*rs): s.X.append(tuple((i,a,u) for (i,a),u in zip(c,r)))
        s.ix={x:n for n,x in enumerate(s.X)}
    def pw(s,x,t):
        o=[]
        for i,a,u in x:
            p=s.p[i];h=s.f[i][a][0];v=t
            if t==0: continue
            while v%p==0 and h>0: v//=p;h-=1;a=s.f[i][a][1]
            if h>0:o.append((i,a,u*v%p**h))
        return tuple(o)
    def graph(s):
        ix={v:n for n,v in enumerate(s.nodes)}
        E=[tuple(ix[v] for v in e) for e in s.E]
        E+=[(ix[(i,a)],ix[(i,q)]) for (i,a) in s.nodes for q in [s.f[i][a][1]] if q is not None]
        return len(ix),E,[(i,s.f[i][a][0]) for i,a in s.nodes]
    def maps(s,T):
        n=len(s.X);E=[];col=[(0,0)]*n
        for k,t in enumerate(T):
            b=n*(1+2*k)
            for x,z in enumerate(s.X):
                E+=[(x,b+x),(b+x,b+n+x),(b+n+x,s.ix[s.pw(z,t)])]
            col+=[(1,k)]*n+[(2,k)]*n
        return n*(1+2*len(T)),E,col
def edge_sets(primes,forests,rng,limit,star=None):
    nodes=[(i,a) for i,f in enumerate(forests) for a in range(len(f))]
    pairs=[(x,y) for x,y in itertools.combinations(nodes,2) if x[0]!=y[0] and (star is None or star in(x[0],y[0]))]
    par=lambda v:None if forests[v[0]][v[1]][1] is None else (v[0],forests[v[0]][v[1]][1])
    def closed(S):
        S=set(map(frozenset,S))
        for x,y in map(tuple,list(S)):
            for a,b in((par(x),y),(x,par(y))):
                if a and b and frozenset((a,b)) not in S:return False
        return True
    def close(S):
        S=set(map(frozenset,S));st=list(S)
        while st:
            x,y=tuple(st.pop())
            for a,b in((par(x),y),(x,par(y))):
                if a and b and frozenset((a,b)) not in S:S.add(frozenset((a,b)));st.append(frozenset((a,b)))
        return S
    if 2**len(pairs)<=limit:
        for m in range(2**len(pairs)):
            S=[pairs[i] for i in range(len(pairs)) if m>>i&1]
            if closed(S):yield S
    else:
        for _ in range(limit):
            q=rng.random();yield [tuple(e) for e in close([e for e in pairs if rng.random()<q])]
