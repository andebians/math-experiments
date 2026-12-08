import random, networkx as nx
from analyze import fg_canon
random.seed(7); agree=0; iso_pairs=0
for trial in range(3000):
    n=random.randint(1,9)
    f=[random.randrange(n) for _ in range(n)]
    if random.random()<0.5:
        p=list(range(n)); random.shuffle(p); g=[0]*n
        for x in range(n): g[p[x]]=p[f[x]]
    else: g=[random.randrange(n) for _ in range(n)]
    D1=nx.DiGraph(); D1.add_nodes_from(range(n)); D1.add_edges_from((x,f[x]) for x in range(n))
    D2=nx.DiGraph(); D2.add_nodes_from(range(n)); D2.add_edges_from((x,g[x]) for x in range(n))
    iso=nx.is_isomorphic(D1,D2); iso_pairs+=iso
    assert iso==(fg_canon(f)==fg_canon(g)), (f,g)
    agree+=1
print('fg_canon agrees with networkx on',agree,'random pairs (',iso_pairs,'isomorphic)')
