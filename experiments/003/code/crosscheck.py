import networkx as nx, sys, random
from networkx.algorithms.isomorphism import GraphMatcher
NET=nx.Graph([(0,1),(1,2),(0,2),(0,3),(1,4),(2,5)])
def hasnet(G): return GraphMatcher(G,NET).subgraph_is_monomorphic()
def saturated(G):
    if hasnet(G): return False
    for u,v in nx.non_edges(G):
        H=G.copy(); H.add_edge(u,v)
        if not hasnet(H): return False
    return True
fn,mode=sys.argv[1],sys.argv[2]
lines=[l.strip() for l in open(fn) if l.strip()]
if mode=='sample': random.seed(1); lines=random.sample(lines,min(len(lines),int(sys.argv[3])))
print(fn, len(lines), 'saturated:', sum(saturated(nx.from_graph6_bytes(l.encode())) for l in lines))
