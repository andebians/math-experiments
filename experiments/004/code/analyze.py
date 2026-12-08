"""Search for G ~5 H but not G ~2 H among exported candidates.
~2 is decided via Theorem 1.7 of arXiv:2609.20516 (P2 = P3): G ~2 H iff Lambda(G) ~= Lambda(H)
(cyclic-subgroup digraph, vertices weighted by order, edge C1->C2 iff C2 proper subgroup of C1).
~5: for every t mod exp, the functional graphs x -> x^t are isomorphic (canonical form of functional graphs)."""
import sys, hashlib
from collections import defaultdict
import networkx as nx, pynauty, time

def load(fn):
    groups=[]; cur=None
    for line in open(fn):
        if line.startswith('G '):
            _,n,i=line.split(); cur=(int(n),int(i),[]); groups.append(cur)
        else: cur[2].append([int(a)-1 for a in line.strip().split(',')])
    return groups

def lam_cert(seqs):
    """nauty certificate of Lambda.  Lambda (weighted strict-inclusion digraph) is determined by its Hasse diagram,
    and every edge goes from larger to smaller order, so the undirected Hasse diagram coloured by order is an
    equivalent complete invariant: Lambda(G) ~= Lambda(H)  <=>  coloured Hasse diagrams isomorphic."""
    subs={}
    for s in seqs: subs.setdefault(frozenset(s),len(s))
    L=sorted(subs,key=len)
    adj={a:[] for a in range(len(L))}
    for a,A in enumerate(L):
        below=[b for b,B in enumerate(L) if len(B)<len(A) and B<A]
        for b in below:   # covering relation: no c with B < C < A
            if not any(L[b]<L[c] for c in below if c!=b): adj[a].append(b)
    ws=sorted({len(C) for C in L})
    col=[set(k for k,C in enumerate(L) if len(C)==w) for w in ws]
    g=pynauty.Graph(len(L),directed=False,adjacency_dict=adj,vertex_coloring=col)
    return (tuple((w,len(c)) for w,c in zip(ws,col)), pynauty.certificate(g))

def lam(seqs):
    subs={}
    for s in seqs: subs.setdefault(frozenset(s),len(s))
    L=list(subs); D=nx.DiGraph()
    for k,C in enumerate(L): D.add_node(k,w=len(C))
    for a,A in enumerate(L):
        for b,B in enumerate(L):
            if B<A: D.add_edge(a,b)
    return D

def fg_canon(f):
    n=len(f); pre=defaultdict(list)
    # find cyclic nodes
    state=[0]*n; oncyc=[False]*n
    for s in range(n):
        path=[]; x=s
        while state[x]==0: state[x]=1; path.append(x); x=f[x]
        if state[x]==1:
            i=path.index(x)
            for y in path[i:]: oncyc[y]=True
        for y in path: state[y]=2
    for x in range(n):
        if not oncyc[x]: pre[f[x]].append(x)
    memo={}
    def tree(x):
        stack=[(x,0)]; 
        while stack:
            y,st=stack.pop()
            if y in memo: continue
            kids=pre[y]
            if st==0:
                stack.append((y,1)); stack.extend((c,0) for c in kids if c not in memo)
            else: memo[y]='('+''.join(sorted(memo[c] for c in kids))+')'
        return memo[x]
    seen=[False]*n; comps=[]
    for s in range(n):
        if oncyc[s] and not seen[s]:
            cyc=[]; x=s
            while not seen[x]: seen[x]=True; cyc.append(tree(x)); x=f[x]
            m=len(cyc); comps.append(min('|'.join(cyc[i:]+cyc[:i]) for i in range(m)))
    return hashlib.sha256(';'.join(sorted(comps)).encode()).hexdigest()

def power_sig(seqs):
    e=1
    import math
    for s in seqs: e=e*len(s)//math.gcd(e,len(s))
    return tuple(fg_canon([s[t%len(s)] for s in seqs]) for t in range(e))

def main():
    groups=[]
    for fn in sys.argv[1:]: groups+=load(fn)
    by_n=defaultdict(list)
    for g in groups: by_n[g[0]].append(g)
    hits=[]; npairs=0
    for n,gs in sorted(by_n.items()):
        t0=time.time(); sig={}
        for (_,i,seqs) in gs: sig[i]=power_sig(seqs)
        cls=defaultdict(list)
        for i,s in sig.items(): cls[s].append(i)
        for s,ids in cls.items():
            if len(ids)<2: continue
            L={i:lam_cert(next(g[2] for g in gs if g[1]==i)) for i in ids}
            for a in range(len(ids)):
                for b in range(a+1,len(ids)):
                    npairs+=1; i,j=ids[a],ids[b]
                    if L[i]!=L[j]: hits.append((n,i,j)); print('CANDIDATE ~5 but Lambda non-iso:',n,i,j,flush=True)
        print('order',n,len(gs),'groups',f'{time.time()-t0:.1f}s',flush=True)
    print('groups',len(groups),'~5-equivalent pairs examined',npairs,'hits',hits)

if __name__=='__main__': main()
