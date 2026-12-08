#!/usr/bin/env python3
"""
Rigorous certificate (exact rational arithmetic only) for a line of 3x3 matrices of linear forms

      L_ij(s,u) = M_ij * s + B_ij * u        (i,j = 1..3)

Claim certified:  for all real s >= 1 and all real u with t1*s <= u <= t2*s

  (T)  the row box  (L11 L12 L13, L21 L22 L23, L31 L32 L33)  and the column box
       (L11 L21 L31, L12 L22 L32, L13 L23 L33) have the same volume and the same half-surface F0
       (polynomial identity in s,u);
  (P)  the nine values are pairwise distinct and > 1;
  (M)  every other way of distributing the nine values over three sides (sides may be empty,
       side = product of its entries) gives a box with half-surface strictly larger than F0.

Consequently, whenever s,u are integers in that sector and the nine values are prime, the squarefree
number n = prod L_ij has exactly two boxes of minimal surface.

How (M) is certified.  Put t = u/s, x_k(t) = M_k + B_k t (the entries at s = 1), R(t) = F0 at s = 1,
N(t) = product of the nine x_k.  For a distribution with sides S1,S2,S3 (index sets):
  (a) some side S has |S| <= 2:   F > n / X_S = X_{S^c}  and  X_{S^c}(s,u) = s^{9-|S|} x_{S^c}(t) >= s^6 x_{S^c}(t),
      so it suffices that   x_{S^c}(t) - R(t) > 0   on [t1,t2]            (46 polynomials);
  (b) some side S has |S| >= 4:   F >= n/X_S + 2 sqrt(n X_S) > 2 sqrt(n X_S)  and X_S >= X_{S'} for a 4-subset S' of S
      (entries > 1), so it suffices that   4 N(t) x_{S'}(t) - R(t)^2 > 0   on [t1,t2]   (126 polynomials);
  (c) all sides have exactly 3 entries (280 partitions; 278 besides rows and columns):
      F - F0 = s^6 (F_pi(t) - R(t)),  so it suffices that  F_pi(t) - R(t) > 0  on [t1,t2]  (278 polynomials).
Every polynomial inequality p > 0 on [t1,t2] is certified twice, independently:
  * Sturm's theorem (no real root in [t1,t2], p(t1) > 0), and
  * recursive bisection with the Taylor bound  p(a+h) >= p(a) - sum_{k>=1} |c_k| (b-a)^k  on [a,b].
"""
import sys, itertools
from fractions import Fraction as Fr

# ---------- exact polynomial arithmetic (lists of Fractions, lowest degree first) ----------
def trim(p):
    p=list(p)
    while len(p)>1 and p[-1]==0: p.pop()
    return p
def padd(p,q):
    n=max(len(p),len(q)); return trim([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(n)])
def psub(p,q):
    n=max(len(p),len(q)); return trim([(p[i] if i<len(p) else 0)-(q[i] if i<len(q) else 0) for i in range(n)])
def pmul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a==0: continue
        for j,b in enumerate(q): r[i+j]+=a*b
    return trim(r)
def pscal(c,p): return trim([c*a for a in p])
def pval(p,x):
    r=Fr(0)
    for a in reversed(p): r=r*x+a
    return r
def pder(p): return trim([i*p[i] for i in range(1,len(p))]) if len(p)>1 else [Fr(0)]
def prem(p,q):
    p=[Fr(a) for a in p]; q=trim([Fr(a) for a in q]); dq=len(q)-1
    while len(p)-1>=dq and not (len(p)==1 and p[0]==0):
        c=p[-1]/q[-1]; sh=len(p)-1-dq
        for i in range(dq+1): p[sh+i]-=c*q[i]
        p.pop()
        if not p: p=[Fr(0)]
        p=trim(p)
        if len(p)-1<dq: break
    return trim(p)
def sturm_chain(p):
    ch=[trim([Fr(a) for a in p]), pder([Fr(a) for a in p])]
    while not (len(ch[-1])==1 and ch[-1][0]==0):
        r=prem(ch[-2],ch[-1]); ch.append(pscal(-1,r))
    ch.pop(); return ch
def sign_changes(ch,x):
    s=[pval(q,x) for q in ch]; s=[v for v in s if v!=0]
    return sum(1 for i in range(len(s)-1) if (s[i]>0)!=(s[i+1]>0))
def positive_sturm(p,a,b):
    """True iff p>0 on [a,b] (p(a)>0, p(b)>0 and no real root in (a,b])."""
    if pval(p,a)<=0 or pval(p,b)<=0: return False
    if len(trim(p))==1: return True
    ch=sturm_chain(p)
    return sign_changes(ch,a)-sign_changes(ch,b)==0
def shift(p,a):
    # coefficients of p(a+h) in h (Horner / synthetic division)
    c=[Fr(x) for x in p]; n=len(c)
    for i in range(n-1):
        for j in range(n-2,i-1,-1): c[j]+=a*c[j+1]
    return c
def positive_bisect(p,a,b,depth=0):
    c=shift(p,a); w=b-a
    lo=c[0]-sum(abs(c[k])*w**k for k in range(1,len(c)))
    if lo>0: return True
    if depth>60: return False
    m=(a+b)/2
    return positive_bisect(p,a,m,depth+1) and positive_bisect(p,m,b,depth+1)
NCHK=[0]
def positive(p,a,b,what):
    NCHK[0]+=1
    ok1=positive_sturm(p,a,b); ok2=positive_bisect(p,a,b)
    if not (ok1 and ok2):
        print("   FAILED:",what,"sturm=",ok1,"bisect=",ok2); return False
    return True

def certify(M,B,t1,t2,verbose=True):
    M=[int(v) for row in M for v in row]; B=[int(v) for row in B for v in row]
    t1=Fr(t1); t2=Fr(t2); ok=True
    x=[[Fr(M[k]),Fr(B[k])] for k in range(9)]          # x_k(t) = M_k + B_k t
    def prod(idx):
        r=[Fr(1)]
        for k in idx: r=pmul(r,x[k])
        return r
    rows=[(0,1,2),(3,4,5),(6,7,8)]; cols=[(0,3,6),(1,4,7),(2,5,8)]
    def Fpart(parts):
        X=[prod(S) for S in parts]
        return padd(padd(pmul(X[0],X[1]),pmul(X[0],X[2])),pmul(X[1],X[2]))
    R=Fpart(rows); C=Fpart(cols)
    # (T) identity
    tie=(R==C)
    if verbose: print("(T) half-surface of rows == half-surface of columns as polynomials:",tie)
    ok&=tie
    # (P) entries >1 and pairwise distinct on [t1,t2] (linear forms: check both endpoints, same sign)
    pos=all(pval(x[k],t1)>1 and pval(x[k],t2)>1 for k in range(9))
    dist=True
    for a in range(9):
        for b in range(a+1,9):
            d=psub(x[a],x[b]); va=pval(d,t1); vb=pval(d,t2)
            if va==0 or vb==0 or (va>0)!=(vb>0): dist=False
    if verbose: print("(P) all nine entries > 1 on the sector:",pos,"; pairwise distinct on the sector:",dist)
    ok&=pos and dist
    N=prod(range(9))
    # (a)
    cnt=0; good=True
    for r in (0,1,2):
        for S in itertools.combinations(range(9),r):
            Sc=[k for k in range(9) if k not in S]
            good&=positive(psub(prod(Sc),R),t1,t2,("a",S)); cnt+=1
    if verbose: print("(a) sides with at most 2 entries: %d polynomial inequalities certified: %s"%(cnt,good))
    ok&=good
    # (b)
    cnt=0; good=True; R2=pmul(R,R)
    for S in itertools.combinations(range(9),4):
        good&=positive(psub(pscal(4,pmul(N,prod(S))),R2),t1,t2,("b",S)); cnt+=1
    if verbose: print("(b) sides with at least 4 entries: %d polynomial inequalities certified: %s"%(cnt,good))
    ok&=good
    # (c) balanced partitions
    parts=set()
    for S1 in itertools.combinations(range(9),3):
        if 0 not in S1: continue
        rest=[k for k in range(9) if k not in S1]
        for S2 in itertools.combinations(rest,3):
            if rest[0] not in S2: continue
            S3=tuple(k for k in rest if k not in S2)
            parts.add((S1,S2,S3))
    assert len(parts)==280
    cnt=0; good=True; mins=[]
    for P in sorted(parts):
        if set(P)==set(rows) or set(P)==set(cols): continue
        D=psub(Fpart(P),R)
        good&=positive(D,t1,t2,("c",P)); cnt+=1
    if verbose: print("(c) balanced 3+3+3 partitions other than rows/columns: %d polynomial inequalities certified: %s"%(cnt,good))
    ok&=good
    if verbose: print("total polynomial positivity checks (each by Sturm AND by bisection):",NCHK[0])
    return ok

if __name__=="__main__":
    # usage: certify_line.py [t1 t2 [m11 ... m33 b11 ... b33]]
    M=[[1367,277,87],[107,1877,193],[238,61,2273]]
    B=[[59,1,-1],[-1,65,1],[1,-1,71]]
    t1=Fr(sys.argv[1]) if len(sys.argv)>1 else Fr(-49,10)
    t2=Fr(sys.argv[2]) if len(sys.argv)>2 else Fr(19,20)
    if len(sys.argv)>3:
        v=[int(x) for x in sys.argv[3:21]]
        M=[v[0:3],v[3:6],v[6:9]]; B=[v[9:12],v[12:15],v[15:18]]
    print("M =",M); print("B =",B); print("sector: %s <= u/s <= %s, s >= 1"%(t1,t2))
    ok=certify(M,B,t1,t2)
    print("CERTIFICATE VALID" if ok else "CERTIFICATE FAILED")
