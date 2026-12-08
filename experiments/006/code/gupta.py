import networkx as nx, subprocess
C=[(1,4,-6),(2,-4,5),(2,-5,6),(4,5,6),(-4,-5,-6),(1,7,-9),(-2,-7,8),(-2,-8,9),(7,8,9),(-7,-8,-9),
   (-1,10,-12),(3,-10,11),(3,-11,12),(10,11,12),(-10,-11,-12),(-1,13,-15),(-3,-13,14),(-3,-14,15),(13,14,15),(-13,-14,-15)]
G=nx.Graph()
for i in range(1,16): G.add_edge(('v',i),('vb',i))
for j,c in enumerate(C,1):
    for l in c: G.add_edge(('w',j),('v',l) if l>0 else ('vb',-l))
print(G.number_of_nodes(),G.number_of_edges(),set(dict(G.degree()).values()),nx.is_connected(G))
open('gupta.g6','w').write(nx.to_graph6_bytes(G,header=False).decode())
from ilp import solve
V=list(G); val,sel=solve(G,'i'); print(val,[V[k] for k in sel])
