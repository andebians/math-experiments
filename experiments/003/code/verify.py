"""Independent verification for the net-saturation classification at n=8,10.
1. Burnside/Polya count of unlabelled graphs with n vertices and e edges, compared with nauty geng layer counts (logs).
2. For each reported graph: brute-force net-freeness (all injective 6-tuples), explicit net witness per non-edge.
3. Pairwise non-isomorphism (networkx VF2) and adjacency lists.
"""
import itertools, json, math, re, glob
from collections import Counter
from fractions import Fraction
import networkx as nx
NET=[(0,1),(1,2),(0,2),(0,3),(1,4),(2,5)]  # ordinary (not induced) containment: only these 6 adjacencies required

def partitions(n,m=None):
    if m is None: m=n
    if n==0: yield []; return
    for k in range(min(n,m),0,-1):
        for p in partitions(n-k,k): yield [k]+p
def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def graph_counts(n):
    """number of unlabelled graphs on n vertices by edge count, via Burnside over S_n acting on pairs"""
    tot=[Fraction(0)]*(n*(n-1)//2+1)
    for p in partitions(n):
        cnt=Counter(p); size=math.factorial(n)
        for k,c in cnt.items(): size//= (k**c)*math.factorial(c)
        # edge orbit lengths
        orb=[]
        for k,c in cnt.items():
            # pairs within one k-cycle
            for _ in range(c):
                if k%2==1: orb+=[k]*((k-1)//2)
                else: orb+=[k]*((k-2)//2)+[k//2]
            for _ in range(c*(c-1)//2): orb+=[k]*k   # between two k-cycles: gcd=k, lcm=k
        ks=list(cnt.items())
        for i in range(len(ks)):
            for j in range(i+1,len(ks)):
                (a,ca),(b,cb)=ks[i],ks[j]; g=math.gcd(a,b); l=a*b//g
                orb+=[l]*(g*ca*cb)
        poly=[1]
        for o in orb: q=[0]*(o+1); q[0]=1; q[o]=1; poly=polymul(poly,q)
        for e,x in enumerate(poly): tot[e]+=Fraction(size*x,math.factorial(n))
    assert all(t.denominator==1 for t in tot)
    return [int(t) for t in tot]

report={}
for n,emax in ((8,12),(10,15)):
    bc=graph_counts(n)
    gc={}
    for f in glob.glob(f'log_n{n}_e*.txt'):
        e=int(re.search(r'_e(\d+)',f).group(1)); gc[e]=int(open(f).read().split()[1])
    ok=all(gc[e]==bc[e] for e in range(emax+1))
    print(f'n={n}: geng layer counts e=0..{emax} match Burnside: {ok}; total graphs checked = {sum(gc[e] for e in range(emax+1))}')
    assert ok
    sat_lower=[e for e in range(emax+1) if open(f'sat_n{n}_e{e}.g6').read().strip()]
    print(f'  edge counts with a saturated graph (e<={emax}): {sat_lower}')
    report[n]={'burnside_match':ok,'counts':{e:bc[e] for e in range(emax+1)}}

def has_net_brute(G):
    V=list(G.nodes())
    for t in itertools.permutations(V,6):
        if all(G.has_edge(t[a],t[b]) for a,b in NET): return t
    return None
out={}
for n in (8,10):
    gs=[l.strip() for l in open(f'satcanon{n}.g6') if l.strip()]
    Gs=[nx.from_graph6_bytes(s.encode()) for s in gs]
    for i,j in itertools.combinations(range(len(Gs)),2): assert not nx.is_isomorphic(Gs[i],Gs[j])
    print(f'n={n}: {len(Gs)} graphs, pairwise non-isomorphic: True')
    for s,G in zip(gs,Gs):
        assert G.number_of_edges()==3*n//2
        assert has_net_brute(G) is None
        wit={}
        for u,v in nx.non_edges(G):
            H=G.copy(); H.add_edge(u,v); t=has_net_brute(H); assert t is not None
            assert all(H.has_edge(t[a],t[b]) for a,b in NET) and len(set(t))==6
            wit[f'{u}-{v}']=list(t)
        out[s]={'n':n,'edges':sorted(map(sorted,G.edges())),'degrees':sorted((d for _,d in G.degree()),reverse=True),
                'adjacency':{v:sorted(G[v]) for v in sorted(G)},'connected':nx.is_connected(G),
                'triangles':sum(nx.triangles(G).values())//3,'net_witness_per_nonedge':wit}
    print(f'  all net-free (brute force over injective 6-tuples) and every non-edge has a verified net witness')
json.dump(out,open('certificates.json','w'),indent=1)
with open('adjacency_lists.txt','w') as f:
    for s,d in out.items():
        f.write(f"{s}  n={d['n']}  degrees={''.join(map(str,d['degrees']))}\n")
        for v,nb in d['adjacency'].items(): f.write(f'  {v}: {nb}\n')
print('wrote certificates.json, adjacency_lists.txt')
