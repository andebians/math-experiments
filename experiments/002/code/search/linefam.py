# Rational lines on the tie sextic through a given integer tie matrix M0.
from fractions import Fraction as Fr
import itertools, math, sys

def boxes(M):
    d=[M[i][0]*M[i][1]*M[i][2] for i in range(3)]
    e=[M[0][j]*M[1][j]*M[2][j] for j in range(3)]
    return d,e
def F3(t): return t[0]*t[1]+t[0]*t[2]+t[1]*t[2]
def G(M):
    d,e=boxes(M); return F3(d)-F3(e)
def zetas(M):
    P1=M[1][0]*M[2][0]-M[0][1]*M[0][2]
    P5=M[1][0]*M[1][2]-M[0][1]*M[2][1]
    P9=M[0][2]*M[1][2]-M[2][0]*M[2][1]
    return Fr(P1)/M[0][0],Fr(P5)/M[1][1],Fr(P9)/M[2][2]

def direction(M,xyz):
    """xyz=(beta23,beta12,beta31) on the conic z1 x^2 + z3 y^2 = z2 z^2. Returns direction matrix B (Fractions) or None."""
    z1,z2,z3=zetas(M); x,y,z=[Fr(v) for v in xyz]
    assert z1*x*x+z3*y*y==z2*z*z
    den=z1*x*M[1][2]+z3*y*M[0][1]-z2*z*M[2][0]
    num=z2*z*M[0][2]-z1*x*M[2][1]-z3*y*M[1][0]
    if den==0: return None
    k=num/den
    b=[[None]*3 for _ in range(3)]
    b[1][2]=x; b[0][1]=y; b[2][0]=z
    b[1][0]=k*y; b[0][2]=k*z; b[2][1]=k*x
    b[0][0]=(M[1][0]*b[2][0]+M[2][0]*b[1][0]-M[0][1]*b[0][2]-M[0][2]*b[0][1])/z1
    b[1][1]=(M[1][0]*b[1][2]+M[1][2]*b[1][0]-M[0][1]*b[2][1]-M[2][1]*b[0][1])/z2
    b[2][2]=(M[0][2]*b[1][2]+M[1][2]*b[0][2]-M[2][0]*b[2][1]-M[2][1]*b[2][0])/z3
    return b,k

def primitive(B):
    den=1
    for r in B:
        for v in r: den=den*v.denominator//math.gcd(den,v.denominator)
    I=[[int(v*den) for v in r] for r in B]
    g=0
    for r in I:
        for v in r: g=math.gcd(g,abs(v))
    if g==0: return None
    return [[v//g for v in r] for r in I]

def online(M,B):
    # exact check: G(M + t B) vanishes at 8 rational points => identically (degree <= 6)
    for t in [Fr(1),Fr(-1),Fr(2),Fr(-2),Fr(1,2),Fr(3),Fr(-3),Fr(1,3)]:
        Mt=[[M[i][j]+t*B[i][j] for j in range(3)] for i in range(3)]
        if G(Mt)!=0: return False
    return True

# all assignments of the 9 cells to 3 sides, modulo relabelling of sides
ASG=None
def assignments():
    global ASG
    if ASG is not None: return ASG
    res=[]
    for a in itertools.product(range(3),repeat=9):
        seen=[]; ok=True
        for v in a:
            if v not in seen:
                if v!=len(seen): ok=False;break
                seen.append(v)
        if ok: res.append(a)
    rows=tuple(i for i in range(3) for j in range(3))
    cols=tuple(j for i in range(3) for j in range(3))
    res=[a for a in res if a!=rows and a!=cols]
    ASG=res
    return ASG

def Fassign(v,a):
    x=[1,1,1]
    for c in range(9): x[a[c]]*=v[c]
    return x[0]*x[1]+x[0]*x[2]+x[1]*x[2]

def margin(Mf):
    """min over all other assignments of F/F_rows - 1 (floats or exact numbers)."""
    A=assignments(); v=[Mf[i][j] for i in range(3) for j in range(3)]
    d=[Mf[i][0]*Mf[i][1]*Mf[i][2] for i in range(3)]
    Fr_=d[0]*d[1]+d[0]*d[2]+d[1]*d[2]
    best=None; ba=None
    for a in A:
        x0=1;x1=1;x2=1
        for c in range(9):
            t=a[c]
            if t==0: x0*=v[c]
            elif t==1: x1*=v[c]
            else: x2*=v[c]
        f=x0*x1+x0*x2+x1*x2
        if best is None or f<best: best=f; ba=a
    return best/Fr_-1.0, ba

def sector(M,B,tmax=None,steps=4000):
    """scan t in (tlo,thi) where all entries positive; return margin>0 interval around 0."""
    lo=-1e18; hi=1e18
    for i in range(3):
        for j in range(3):
            if B[i][j]>0: lo=max(lo,-M[i][j]/B[i][j])
            elif B[i][j]<0: hi=min(hi,-M[i][j]/B[i][j])
    # search outward from 0
    def pos(t):
        Mt=[[M[i][j]+t*B[i][j] for j in range(3)] for i in range(3)]
        return margin(Mt)[0]
    m0=pos(0.0)
    if m0<=0: return None
    res=[]
    for sgn,lim in ((-1,lo),(1,hi)):
        a=0.0; step=abs(lim)/steps if abs(lim)<1e17 else 1.0
        b=None; t=0.0
        # geometric expansion
        st=abs(lim)*1e-4 if abs(lim)<1e17 else 1e-3
        t=sgn*st; last=0.0; found=None
        while abs(t)<abs(lim)*0.999999:
            if pos(t)<=0: found=t;break
            last=t; t*=1.3
        if found is None: res.append(sgn*abs(lim)); continue
        a,b=last,found
        for _ in range(60):
            mid=(a+b)/2
            if pos(mid)>0: a=mid
            else: b=mid
        res.append(a)
    return m0,res[0],res[1],lo,hi
