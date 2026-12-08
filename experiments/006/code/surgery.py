# Generate cubic graphs on n0-|S| vertices obtained from a source cubic graph by deleting vertex set S
# and re-adding edges among the deficient vertices in all possible ways (simple, cubic, connected).
import sys, itertools, networkx as nx
def matchings(stubs):
    if not stubs: yield []; return
    a=stubs[0]
    for j in range(1,len(stubs)):
        b=stubs[j]
        if a==b: continue
        rest=stubs[1:j]+stubs[j+1:]
        for m in matchings(rest): yield [(a,b)]+m
def surgeries(G, S):
    H=G.copy(); H.remove_nodes_from(S)
    stubs=sorted([v for v in H for _ in range(3-H.degree(v))])
    seen=set()
    for m in matchings(stubs):
        key=tuple(sorted(tuple(sorted(e)) for e in m))
        if key in seen: continue
        seen.add(key)
        if len(set(key))<len(key): continue
        if any(H.has_edge(a,b) for a,b in key): continue
        K=H.copy(); K.add_edges_from(key)
        if nx.is_connected(K): yield nx.convert_node_labels_to_integers(K)
if __name__=='__main__':
    src=nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode()); mode=sys.argv[2]
    out=sys.stdout
    if mode=='pair':      # delete any 2 vertices (48 -> 46)
        sets=itertools.combinations(src.nodes(),2)
    elif mode=='lit2cl':  # delete a matched pair (an edge uv) + 2 further vertices (50 -> 46)
        sets=(tuple(e)+c for e in src.edges() for c in itertools.combinations([w for w in src if w not in e],2))
    n=0
    for S in sets:
        for K in surgeries(src,S):
            out.write(nx.to_graph6_bytes(K,header=False).decode()); n+=1
    sys.stderr.write(f'generated {n}\n')
