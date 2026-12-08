# Formula-graph surgery: source = formula graph of an unsat (3,2,2) formula (k vars, 20 clauses, q=0).
# Delete variable pair x and two clause vertices c,d; rewire freed stubs with clause stubs -> literal stubs only,
# leftover literal stubs paired into exactly one extra literal-literal edge (q=1).
# Old matching minus x stays maximal (unmatched = clause vertices, never joined), so mu* <= k-1 = 14 (and >= 14).
import sys, json, itertools, networkx as nx
def fgraph(C,k):
    G=nx.Graph()
    for i in range(1,k+1): G.add_edge(('v',i),('vb',i))
    for j,c in enumerate(C):
        for l in c: G.add_edge(('w',j),('v',l) if l>0 else ('vb',-l))
    return G
def gen(G,k,ncl):
    lits=[n for n in G if n[0]!='w']
    for x in range(1,k+1):
        nbr={j for j in range(ncl) if G.has_edge(('w',j),('v',x)) or G.has_edge(('w',j),('vb',x))}
        for c,d in itertools.combinations(range(ncl),2):
            if MODE=='own' and not (c in nbr and d in nbr): continue
            if MODE=='one' and not (c in nbr or d in nbr): continue
            H=G.copy(); H.remove_nodes_from([('v',x),('vb',x),('w',c),('w',d)])
            cst=[v for v in H if v[0]=='w' for _ in range(3-H.degree(v))]
            lst=[v for v in H if v[0]!='w' for _ in range(3-H.degree(v))]
            if len(lst)-len(cst)!=2: continue
            # assign each clause stub a distinct literal stub (as multiset), then pair remaining 2
            seen=set()
            for perm in itertools.permutations(range(len(lst)),len(cst)):
                E=tuple(sorted((cst[i],lst[p]) for i,p in enumerate(perm)))
                rest=[lst[p] for p in range(len(lst)) if p not in perm]
                key=(E,tuple(sorted(rest)))
                if key in seen: continue
                seen.add(key)
                a,b=rest
                if a==b or a[1]==b[1]: continue      # loop or a matched pair (multi-edge)
                K=H.copy(); ok=True
                for u,v in E+((a,b),):
                    if K.has_edge(u,v): ok=False;break
                    K.add_edge(u,v)
                if not ok or not all(K.degree(v)==3 for v in K) or not nx.is_connected(K): continue
                yield nx.convert_node_labels_to_integers(K)
if __name__=='__main__':
    MODE=sys.argv[2]
    C=json.load(open(sys.argv[1])) ; k=max(abs(l) for c in C for l in c)
    n=0
    for K in gen(fgraph(C,k),k,len(C)):
        sys.stdout.write(nx.to_graph6_bytes(K,header=False).decode()); n+=1
    sys.stderr.write(f'generated {n}\n')
