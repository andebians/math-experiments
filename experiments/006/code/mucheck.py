import sys, networkx as nx
sys.path.insert(0,'.')
from ilp import solve
from collections import Counter
c=Counter(); best=[]
for line in open(sys.argv[1]):
    g6=line.split()[-1]; G=nx.from_graph6_bytes(g6.encode())
    mu=solve(G,'m')[0]; c[mu]+=1
    if mu<=14: best.append(g6)
print(c); print('mu*=14 among hits:',len(best))
open(sys.argv[2],'w').write('\n'.join(best)+('\n' if best else ''))
