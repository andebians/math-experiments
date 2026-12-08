import itertools, networkx as nx
from collections import defaultdict
from analyze import load, lam_cert, lam
gs=[g for g in load('cand_2_200.txt') if g[0]<=72]
by=defaultdict(list)
for g in gs: by[g[0]].append(g)
n_eq=n_ne=0
for n,L in by.items():
    for a,b in itertools.combinations(L,2):
        c=lam_cert(a[2])==lam_cert(b[2])
        v=nx.is_isomorphic(lam(a[2]),lam(b[2]),node_match=lambda x,y:x['w']==y['w'])
        assert c==v,(n,a[1],b[1]); n_eq+=c; n_ne+=(not c)
print('lam_cert agrees with VF2 on weighted digraphs:',n_eq,'iso pairs,',n_ne,'non-iso pairs (orders<=72)')
