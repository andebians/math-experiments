import sys,random,time
from lib import *
flat=lambda k:[(1,None)]*k
def run(name,primes,forests,T,limit,star=None,spectrum=False):
    t0=time.time();rng=random.Random(1)
    S=[Sys(primes,forests,e) for e in edge_sets(primes,forests,rng,limit,star)]
    S=[s for s in S if len(s.X)<=900]
    g=certs([s.graph() for s in S]);rep={}
    for s,c in zip(S,g):rep.setdefault(c,s)
    R=list(rep.values());m=certs([s.maps(T) for s in R])
    if spectrum:
        from collections import Counter
        def spec(s):return tuple(sorted(Counter(math.prod(s.p[i]**s.f[i][a][0] for i,a,u in x) for x in s.X).items()))
        m=[(c,spec(s)) for c,s in zip(m,R)]
    d=len(m)-len(set(m))
    print(f"{name}: T={T} systems={len(S)} classes(all powers)={len(R)} classes(T)={len(set(m))} -> {'OK' if d==0 else 'COLLISIONS '+str(d)}  [{time.time()-t0:.0f}s]",flush=True)
    return d
part=sys.argv[1]
two=[(1,None),(2,0)];two2=[(1,None),(2,0),(2,0)];mix=[(1,None),(1,None),(2,0)]
if part=="A":   # Theorem 2, m=2,k=2 and m=3,k=3, squarefree and with height 2
    run("m2 flat 3,3",(2,3),[flat(3),flat(3)],[2,3],600)
    run("m2 flat 4,4",(2,3),[flat(4),flat(4)],[2,3],3000)
    run("m2 heights",(2,3),[two2,mix],[2,3],4000)
    run("m3 flat 2,2,2",(2,3,5),[flat(2)]*3,[6,10,15],5000)
    run("m3 flat 3,2,2",(2,3,5),[flat(3),flat(2),flat(2)],[6,10,15],1500)
if part=="B":
    run("m3 heights a",(2,3,5),[two,two,flat(1)],[6,10,15],3000)
    run("m3 heights b",(2,3,5),[mix,flat(2),flat(1)],[6,10,15],3000)
    run("m3 heights c",(3,2,5),[mix,two,flat(1)],[6,15,10],2000)
if part=="C":
    run("m4 flat 2,2,1,1",(2,3,5,7),[flat(2),flat(2),flat(1),flat(1)],[30,14,21,5],400)
    run("m4 flat 2,1,1,1",(2,3,5,7),[flat(2),flat(1),flat(1),flat(1)],[30,14,21,5],600)
if part=="D":   # Theorem 3: hub last; s=0 mod hub, primitive elsewhere; t converse
    def st(sp,hub):
        prim={2:1,3:2,5:2,7:3,11:2}
        P=math.prod(sp)
        s=next(s for s in range(hub,10**6,hub) if s%hub**2 and all(s%q==prim[q] for q in sp))
        t=next(t for t in range(P,10**6,P) if t%hub==prim[hub]);return [s,t]
    for sp,hub,f in(((2,3,5),7,(2,2,1,2)),((3,5,7),2,(2,2,1,3)),((2,3),5,(3,3,3)),((2,5,7),3,(2,1,2,3)),((2,3,5),11,(2,2,2,1))):
        run(f"star {sp} hub {hub}",sp+(hub,),[flat(k) for k in f],st(sp,hub),1200,star=len(sp),spectrum=True)
