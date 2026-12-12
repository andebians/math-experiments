"""For anchors in pairing position with Gaussian-rational coordinates, find all (4,4) forms F(z,w)
singular at the eight marked points (a_k, conj a_k) and (inf, inf).  Exact arithmetic over Q(i)."""
from fractions import Fraction as Fr
class G:
    __slots__=("r","i")
    def __init__(s,r=0,i=0): s.r=Fr(r); s.i=Fr(i)
    def __add__(s,o): o=G.c(o); return G(s.r+o.r,s.i+o.i)
    __radd__=__add__
    def __sub__(s,o): o=G.c(o); return G(s.r-o.r,s.i-o.i)
    def __neg__(s): return G(-s.r,-s.i)
    def __mul__(s,o): o=G.c(o); return G(s.r*o.r-s.i*o.i, s.r*o.i+s.i*o.r)
    __rmul__=__mul__
    def inv(s): n=s.r*s.r+s.i*s.i; return G(s.r/n,-s.i/n)
    def __truediv__(s,o): return s*G.c(o).inv()
    def __eq__(s,o): o=G.c(o); return s.r==o.r and s.i==o.i
    def nz(s): return s.r!=0 or s.i!=0
    def conj(s): return G(s.r,-s.i)
    def __pow__(s,k):
        x=G(1)
        for _ in range(k): x=x*s
        return x
    @staticmethod
    def c(x): return x if isinstance(x,G) else G(x)
    def __repr__(s): return "(%s%+si)"%(s.r,s.i) if s.i else str(s.r)
def rref(rows,ncols):
    A=[r[:] for r in rows]; piv=[]; rk=0
    for c in range(ncols):
        p=next((r for r in range(rk,len(A)) if A[r][c].nz()),None)
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]; v=A[rk][c]; A[rk]=[x/v for x in A[rk]]
        for r in range(len(A)):
            if r!=rk and A[r][c].nz():
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[rk])]
        piv.append(c); rk+=1
    return A[:rk],piv
def kernel(rows,n):
    R,piv=rref(rows,n); free=[c for c in range(n) if c not in piv]; basis=[]
    for f in free:
        v=[G(0)]*n; v[f]=G(1)
        for i,pc in enumerate(piv): v[pc]=-R[i][f]
        basis.append(v)
    return basis
idx=[(i,j) for i in range(5) for j in range(5)]
def conds(anchors):
    rows=[]
    for a in anchors:
        b=a.conj()
        rows.append([a**i*b**j for (i,j) in idx])
        rows.append([G(i)*a**(i-1)*b**j if i>0 else G(0) for (i,j) in idx])
        rows.append([G(j)*a**i*b**(j-1) if j>0 else G(0) for (i,j) in idx])
    for (ii,jj) in [(4,4),(3,4),(4,3)]:
        rows.append([G(1) if (i,j)==(ii,jj) else G(0) for (i,j) in idx])
    return rows
def poly_str(v):
    return " + ".join("%s*z^%d*w^%d"%(c,i,j) for c,(i,j) in zip(v,idx) if c.nz())
def mul22(u,v):  # product of two (2,2)-forms given as dict
    out={}
    for (i,j),c in u.items():
        for (k,l),d in v.items():
            out[(i+k,j+l)]=out.get((i+k,j+l),G(0))+c*d
    return out
def through22(anchors):
    idx2=[(i,j) for i in range(3) for j in range(3)]
    rows=[[a**i*a.conj()**j for (i,j) in idx2] for a in anchors]
    rows.append([G(1) if (i,j)==(2,2) else G(0) for (i,j) in idx2])  # through (inf,inf)
    K=kernel(rows,9)
    return [dict(zip(idx2,v)) for v in K]
if __name__=="__main__":
    configs={
     "Ex4.28 (symmetric)":[G(0),G(2),G(Fr(1,2)),G(3),G(Fr(1,3)),G(0,1),G(0,-1)],
     "Ex4.28 (second)":[G(0),G(2),G(Fr(1,2)),G(1,2),G(1,-2)/5,G(-1,3),G(-1,-3)/10],
    }
    for name,anc in configs.items():
        K=kernel(conds(anc),25)
        Q=through22(anc)
        print(name,": dim of (4,4)-forms singular at the 8 points =",len(K),"; dim of (2,2)-forms through them =",len(Q))
        if len(Q)==1 and len(K)==1:
            q2=mul22(Q[0],Q[0]); v=K[0]
            k0=next(t for t,c in enumerate(v) if c.nz()); lam=q2.get(idx[k0],G(0))/v[k0]
            same=all((q2.get(idx[t],G(0))-lam*v[t])==G(0) for t in range(25))
            print("   the unique form is a scalar multiple of Q^2:",same)
            assert same
        assert (len(K),len(Q)) == {"Ex4.28 (symmetric)":(4,2),"Ex4.28 (second)":(1,1)}[name]
    print("OK: pairing checks match")
