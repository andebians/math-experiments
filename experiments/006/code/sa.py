import networkx as nx, random, sys, time
from ilp import solve
random.seed(int(sys.argv[2]))
G=nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode())
def score(G): 
    i=solve(G,'i')[0]; m=solve(G,'m')[0]; return i-m,i,m
cur=score(G); print('start',cur,flush=True); t0=time.time(); it=0
while time.time()-t0<float(sys.argv[3]):
    it+=1
    H=G.copy()
    try: nx.double_edge_swap(H,1,max_tries=100)
    except Exception: continue
    if not nx.is_connected(H): continue
    s=score(H)
    if s[0]>0: print('COUNTEREXAMPLE',s,nx.to_graph6_bytes(H,header=False).decode().strip(),flush=True); open('cex.g6','a').write(nx.to_graph6_bytes(H,header=False).decode()); break
    if s[0]>=cur[0]: G=H; cur=s
print('iters',it,'final',cur)
