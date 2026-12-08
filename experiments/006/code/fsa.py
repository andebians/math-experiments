import networkx as nx, random, sys, time, math
from ilp import solve
seed=int(sys.argv[1]); k=int(sys.argv[2]); T=float(sys.argv[3]); random.seed(seed)
G0=[(1,4,-6),(2,-4,5),(2,-5,6),(4,5,6),(-4,-5,-6),(1,7,-9),(-2,-7,8),(-2,-8,9),(7,8,9),(-7,-8,-9),
   (-1,10,-12),(3,-10,11),(3,-11,12),(10,11,12),(-10,-11,-12),(-1,13,-15),(-3,-13,14),(-3,-14,15),(13,14,15),(-13,-14,-15)]
if k==15 and seed%2==0: C=[list(c) for c in G0]
else:
    lits=[l for v in range(1,k+1) for l in (v,v,-v,-v)]
    while True:
        random.shuffle(lits); C=[lits[3*j:3*j+3] for j in range(len(lits)//3)]
        if all(len(set(c))==3 for c in C): break
def graph(C):
    G=nx.Graph()
    for i in range(1,k+1): G.add_edge(('v',i),('vb',i))
    for j,c in enumerate(C):
        for l in c: G.add_edge(('w',j),('v',l) if l>0 else ('vb',-l))
    return G
def score(C): return solve(graph(C),'i')[0]-k
cur=score(C); best=cur; t0=time.time(); it=0; temp=0.5
print('start',cur,flush=True)
while time.time()-t0<T:
    it+=1
    D=[c[:] for c in C]
    a,b=random.sample(range(len(D)),2); x,y=random.randrange(3),random.randrange(3)
    D[a][x],D[b][y]=D[b][y],D[a][x]
    if len(set(D[a]))<3 or len(set(D[b]))<3: continue
    s=score(D)
    if s>0:
        G=graph(D); print('COUNTEREXAMPLE',s,solve(G,'i')[0],solve(G,'m')[0],D,flush=True)
        open('fcex.txt','a').write(repr((k,D))+'\n'); break
    if s>=cur or random.random()<math.exp((s-cur)/temp): C=D; cur=s
    if cur>best: best=cur
print('iters',it,'best',best,'cur',cur)
