# For every known positive-margin integer tie matrix M0: all rational lines (small conic points, all 6 transversals),
# keep those with no local obstruction at p=2,3,5,7 and primitive forms; report sector widths.
from linefam import *
import re, glob, math, itertools, sys
files=glob.glob('../data/zeta_family_search_raw.txt')
mats=set()
for f in files:
    for line in open(f):
        m=re.search(r'M=\[\[(\d+),(\d+),(\d+)\],\[(\d+),(\d+),(\d+)\],\[(\d+),(\d+),(\d+)\]\]',line)
        if m:
            v=tuple(int(x) for x in m.groups()); mats.add(v)
mats=sorted(mats, key=lambda v:max(v))
print(len(mats),"matrices",file=sys.stderr)

def conic_points(z1,z2,z3,H):
    pts=[]
    for x in range(-H,H+1):
        for y in range(0,H+1):
            if (x,y)==(0,0) or (y==0 and x<0): continue
            r=(z1*x*x+z3*y*y)/z2
            if r<=0: continue
            n,dn=r.numerator,r.denominator
            zn=math.isqrt(n); zd=math.isqrt(dn)
            if zn*zn==n and zd*zd==dn:
                # (x,y,zn/zd) -> scale to integers
                X,Y,Z=x*zd,y*zd,zn
                g=math.gcd(math.gcd(abs(X),abs(Y)),Z)
                X//=g;Y//=g;Z//=g
                pts.append((X,Y,Z)); pts.append((X,Y,-Z))
    return sorted(set(pts))

def local_ok(M,B):
    # forms L_ij = M_ij s + B_ij u ; need for each p in 2,3,5,7 a pair (s,u) mod p with all forms nonzero; forms primitive
    for i in range(3):
        for j in range(3):
            if math.gcd(M[i][j],abs(B[i][j]))!=1: return False
    for p in (2,3,5,7):
        ok=False
        for s in range(p):
            for u in range(p):
                if all((M[i][j]*s+B[i][j]*u)%p for i in range(3) for j in range(3)): ok=True;break
            if ok: break
        if not ok: return False
    return True

H=int(sys.argv[1]) if len(sys.argv)>1 else 8
res=[]
for v in mats:
    M=[list(v[0:3]),list(v[3:6]),list(v[6:9])]
    if G(M)!=0: continue
    m0=margin(M)[0]
    if m0<=1e-9: continue
    for perm in itertools.permutations(range(3)):
        Mp=[[M[i][perm[j]] for j in range(3)] for i in range(3)]
        z1,z2,z3=zetas(Mp)
        if z1==0 or z2==0 or z3==0: continue
        for p in conic_points(z1,z2,z3,H):
            r=direction(Mp,p)
            if r is None: continue
            Bq,k=r
            if k==0: continue
            Bi=primitive(Bq)
            if Bi is None: continue
            # back to original column order
            B=[[0]*3 for _ in range(3)]
            for i in range(3):
                for j in range(3): B[i][perm[j]]=Bi[i][j]
            if not online(M,B): print("NOT ON LINE?!",M,B); continue
            if not local_ok(M,B): continue
            s=sector(M,B)
            if s is None: continue
            _,tl,th,lo,hi=s
            mb=max(abs(x) for r_ in B for x in r_)
            res.append((mb,M,B,tl,th,m0,perm,p))
            print("M0=%s B=%s t in (%.6g,%.6g) margin0=%.3g perm=%s pt=%s"%(M,B,tl,th,m0,perm,p)); sys.stdout.flush()
print(len(res),"obstruction-free lines",file=sys.stderr)
