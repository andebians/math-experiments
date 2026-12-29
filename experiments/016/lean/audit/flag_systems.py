import itertools,math
from collections import Counter
from lib import *
flat=lambda k:[(1,None)]*k
def phi_check(X,Y,a,b,vm):
    """Lemma 5.1: vm maps vertices X->Y; check bijection and all t mod E with (p_a|t => p_b|t)."""
    E=math.prod(X.p);nb=lambda S,u:sorted(v for v in S.nodes if v[0]==b and frozenset((u,v)) in S.E)
    eta={}
    for u in X.nodes:
        if u[0]==a:
            n1,n2=nb(X,u),nb(Y,vm[u]);assert len(n1)==len(n2);eta[u]=dict(zip(n1,n2))
    def f(x):
        d={i:(i,n) for i,n,_ in x}
        o=[]
        for i,n,r in x:
            w=eta[d[a]][d[b]] if i==b and a in d and b in d else vm[(i,n)]
            o.append((w[0],w[1],r))
        return tuple(sorted(o))
    img={x:f(x) for x in X.X};assert set(img.values())==set(Y.X) and len(X.X)==len(Y.X)
    ts=[t for t in range(E) if t%X.p[a] or t%X.p[b]==0]
    return all(img[X.pw(x,t)]==Y.pw(img[x],t) for t in ts for x in X.X),len(ts)
def comps(S):
    adj={v:[] for v in S.nodes}
    for e in S.E:
        x,y=tuple(e);adj[x].append(y);adj[y].append(x)
    seen=set();out=[]
    for v in S.nodes:
        if v in seen:continue
        st=[v];seen.add(v);C=[]
        while st:
            x=st.pop();C.append(x)
            for y in adj[x]:
                if y not in seen:seen.add(y);st.append(y)
        c4=sum(math.comb(len([z for z in adj[x] if z[0]==j and z in adj[y]]),2) for x,y in itertools.combinations(C,2) if x[0]==y[0] for j in range(len(S.p)) if j>x[0])
        tri=any(z in adj[x] for x in C for y in adj[x] for z in adj[y])
        out.append((len(C),c4,tri))
    return Counter(out)
P=(2,3,5)
base=[((a,i),(b,i)) for a,b in((0,1),(1,2)) for i in range(4)]
X=Sys(P,[flat(4)]*3,base+[((0,i),(2,(i+1)%4)) for i in range(4)]);Y=Sys(P,[flat(4)]*3,base+[((0,i),(2,j)) for i,j in((0,1),(1,0),(2,3),(3,2))])
print("85-pair",len(X.X),len(Y.X),comps(X),comps(Y))
# vertex maps: isomorphism on the two edge sets not {a,b}
ok=[]
for a,b in itertools.permutations(range(3),2):
    keep=[(c,d) for c,d in((0,1),(1,2),(0,2)) if {c,d}!={a,b}]
    ed=lambda S,c,d:{tuple(e)[0] if tuple(e)[0][0]==c else tuple(e)[1]:(tuple(e)[1] if tuple(e)[0][0]==c else tuple(e)[0]) for e in S.E if {v[0] for v in e}=={c,d}}
    mid=(set(keep[0])&set(keep[1])).pop();vm={}
    for i in range(4):
        vm[(mid,i)]=(mid,i)
        for c,d in keep:
            o=d if c==mid else c
            vm[ed(X,mid,o)[(mid,i)]]=ed(Y,mid,o)[(mid,i)]
    ok.append(phi_check(X,Y,a,b,vm))
print("85-pair: witness for all 6 implication monoids:",ok)
def deck(p,parity):
    m=len(p);prs=list(itertools.combinations(range(m),2));bits=[s for s in itertools.product((0,1),repeat=len(prs)) if sum(s)%2==parity]
    E=[]
    for n,s in enumerate(bits):
        for (a,b),z in zip(prs,s):
            for h in(0,1):
                L=[(a,8*n+4*h+i) for i in range(4)];R=[(b,8*n+4*(1-h)+i) for i in range(4)]
                for i in range(4):
                    for j in((i,(i+1)%4) if z==0 else (i,i^1)):E.append((L[i],R[j]))
    return Sys(p,[flat(8*len(bits))]*m,E),bits,prs
A,ba,pr=deck(P,0);B,bb,_=deck(P,1);pos={s:i for i,s in enumerate(bb)}
print("deck m=3",len(A.X),len(B.X),"\n even",comps(A),"\n odd ",comps(B))
res=[]
for a,b in itertools.permutations(range(3),2):
    q=pr.index(tuple(sorted((a,b))))
    vm={(c,v):(c,8*pos[tuple(x^(i==q) for i,x in enumerate(ba[v//8]))]+v%8) for c,v in A.nodes}
    res.append(phi_check(A,B,a,b,vm))
print("deck m=3 witnesses for all 6 monoids:",res)
# Section 6: spectra of F_7^n : B_0^n with eps_i*chi_pi(i)
def B0():
    el=[(x,y,e,c) for x in range(3) for y in range(3) for e in(1,-1) for c in range(3)]
    def mul(g,h):
        x,y,e,c=h[0],h[1],h[2],h[3]; vx,vy=(x+g[3]*y)*g[2],y*g[2]
        return ((g[0]+vx)%3,(g[1]+vy)%3,g[2]*e,(g[3]+c)%3)
    T=Counter()
    for g in el:
        n=1;h=g
        while h!=(0,0,1,0):h=mul(h,g);n+=1
        T[(n,g[2],g[3])]+=1
    return T
T=B0();print("B0 types",dict(T))
def spec(pi):
    n=len(pi);out=Counter();w={0:1,1:2,2:4}
    for ty in itertools.product(T,repeat=n):
        cnt=math.prod(T[t] for t in ty);o=math.lcm(*[t[0] for t in ty])
        d=sum((ty[i][1]*w[ty[pi[i]][2]])%7==1 for i in range(n))
        out[o]+=cnt*7**(n-d);out[7*o]+=cnt*(7**n-7**(n-d))
    return dict(sorted((k,v) for k,v in out.items() if v))
print("n=2 spectra equal",spec((0,1))==spec((1,0)),spec((0,1)));print("n=4 spectra equal",spec((1,2,3,0))==spec((1,0,3,2)))
# degree distribution of order-3 elements in E_{2,3}, reconstructed by {14,21}
def deg(pi):
    n=len(pi);ty=[("1",9,1,1),("F",0,1,8),("g",3,0,6),("b",0,0,12)];D=Counter()
    for t in itertools.product(ty,repeat=n):
        D[math.prod(1+t[i][1]*(7 if t[pi[i]][2] else 1) for i in range(n))]+=math.prod(x[3] for x in t)*7**sum(1-t[pi[i]][2] for i in range(n))
    return D
print("degree distributions differ n=2,4:",deg((0,1))!=deg((1,0)),deg((1,2,3,0))!=deg((1,0,3,2)))
