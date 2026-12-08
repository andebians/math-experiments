import networkx as nx, numpy as np, sys
from scipy.optimize import milp, LinearConstraint, Bounds
def solve(G, kind):
    V=list(G); idx={v:k for k,v in enumerate(V)}; n=len(V)
    if kind in 'ig':
        rows=[];lo=[];hi=[]
        for v in V:
            r=np.zeros(n); r[idx[v]]=1
            for u in G[v]: r[idx[u]]=1
            rows.append(r);lo.append(1);hi.append(np.inf)
        if kind=='i':
            for u,v in G.edges():
                r=np.zeros(n); r[idx[u]]=r[idx[v]]=1; rows.append(r);lo.append(0);hi.append(1)
        m=n
    else:
        E=list(G.edges()); m=len(E); rows=[];lo=[];hi=[]
        for v in V:
            r=np.zeros(m)
            for k,e in enumerate(E):
                if v in e: r[k]=1
            rows.append(r);lo.append(0);hi.append(1)
        for k,(u,v) in enumerate(E):
            r=np.zeros(m)
            for q,e in enumerate(E):
                if u in e or v in e: r[q]=1
            rows.append(r);lo.append(1);hi.append(np.inf)
    res=milp(np.ones(m),constraints=LinearConstraint(np.array(rows),lo,hi),integrality=np.ones(m),bounds=Bounds(0,1))
    assert res.status==0, res.message
    return round(res.fun), [k for k in range(m) if res.x[k]>0.5]
if __name__=='__main__':
    for line in open(sys.argv[1]):
        G=nx.from_graph6_bytes(line.strip().encode())
        print('i=',solve(G,'i')[0],'gamma=',solve(G,'g')[0],'mu*=',solve(G,'m')[0])
