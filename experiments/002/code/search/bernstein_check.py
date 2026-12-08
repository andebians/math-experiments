# Coefficient-sign certificate for Theorem A (the same computation the Lean kernel performs in
# lean/BoxFamilyCore.lean, theorem chk_all), in plain Python with exact integers.
#
# Sector  n0/den <= u/s <= n1/den.  Put A = den*u - n0*s >= 0, B = n1*s - den*u >= 0.  Then
#   den*(n1-n0) * L_j(s,u) = P_j*A + Q_j*B,   P_j = den*m_j + b_j*n1,  Q_j = den*m_j + b_j*n0,
# so every product of forms is a homogeneous polynomial in A, B (list of coefficients).
# Checked: (i) all P_j, Q_j > 0; (ii) F(rows) == F(columns) as polynomials; (iii) for each of the 278
# other partitions into three triples, F(partition) - F(rows) has only positive coefficients;
# (iv) for each pair {i,j}, (product of the other seven forms) - den*(A+B)*F(rows) has only positive
# coefficients (this handles every distribution with a side carrying at most two values, using s >= 1).
# usage: python3 bernstein_check.py [den n0 n1]      (default 100 -494 96)
import itertools, sys
from fractions import Fraction as Fr
M=[1367,277,87,107,1877,193,238,61,2273]
Bv=[59,1,-1,-1,65,1,1,-1,71]
ROWS=[(0,1,2),(3,4,5),(6,7,8)]
COLS=[(0,3,6),(1,4,7),(2,5,8)]
def mullin(P,Q,l):  # (P*A+Q*B)*l ; l=[c0..cd] coefficient of A^k B^(d-k)
    d=len(l)
    out=[0]*(d+1)
    for k,c in enumerate(l):
        out[k]+=Q*c; out[k+1]+=P*c
    return out
def prod(idx,tab):
    l=[1]
    for i in idx: l=mullin(tab[i][0],tab[i][1],l)
    return l
def Fpoly(blocks,tab):
    # sum over k of product of entries NOT in block k (only valid for homogeneous case 3+3+3)
    tot=None
    for k in range(3):
        idx=[i for j in range(3) if j!=k for i in blocks[j]]
        p=prod(idx,tab)
        tot=p if tot is None else [a+b for a,b in zip(tot,p)]
    return tot
# all 280 balanced partitions
def partitions():
    res=[]
    items=list(range(9))
    for b0 in itertools.combinations(items[1:],2):
        B0=(0,)+b0
        rest=[i for i in items if i not in B0]
        for b1 in itertools.combinations(rest[1:],2):
            B1=(rest[0],)+b1
            B2=tuple(i for i in rest if i not in B1)
            res.append((B0,B1,B2))
    return res
PARTS=partitions()
assert len(PARTS)==280
def norm(p): return tuple(sorted(tuple(sorted(b)) for b in p))
SPECIAL={norm(ROWS),norm(COLS)}
OTHERS=[p for p in PARTS if norm(p) not in SPECIAL]
assert len(OTHERS)==278
PAIRS=list(itertools.combinations(range(9),2))
def table(n0,n1,den):
    # sub-sector tau in [n0/den, n1/den]; A=den*u-n0*s>=0, B=n1*s-den*u>=0
    return [(den*M[i]+Bv[i]*n1, den*M[i]+Bv[i]*n0) for i in range(9)]
def ok(n0,n1,den,verbose=False):
    tab=table(n0,n1,den)
    if any(p<=0 or q<=0 for p,q in tab): return False
    R=Fpoly(ROWS,tab)
    C=Fpoly(COLS,tab)
    if R!=C: return False   # tie identity (as polynomials)
    for p in OTHERS:
        D=[a-b for a,b in zip(Fpoly(p,tab),R)]
        if min(D)<=0:
            if verbose: print('fail balanced',p,D)
            return False
    R7=mullin(den,den,R)   # (den*(A+B))*R
    for (i,j) in PAIRS:
        T=prod([k for k in range(9) if k not in (i,j)],tab)
        D=[a-b for a,b in zip(T,R7)]
        if min(D)<=0:
            if verbose: print('fail pair',(i,j),D)
            return False
    return True
if __name__=='__main__':
    den=int(sys.argv[1]) if len(sys.argv)>1 else 100
    lo=int(sys.argv[2]) if len(sys.argv)>2 else -494
    hi=int(sys.argv[3]) if len(sys.argv)>3 else 96
    good=ok(lo,hi,den,True)
    print('sector %d/%d <= u/s <= %d/%d: all coefficient checks %s'%(lo,den,hi,den,'PASS' if good else 'FAIL'))
    if good:
        tab=table(lo,hi,den)
        R=Fpoly(ROWS,tab)
        w=min((min(Fr(a-b,b) for a,b in zip(Fpoly(p,tab),R)),p) for p in OTHERS)
        print('smallest relative coefficient of F(partition)-F(rows): %.3e at partition %s'%(float(w[0]),w[1]))
        R7=mullin(den,den,R)
        w2=min((min(Fr(a-b,b) for a,b in zip(prod([k for k in range(9) if k not in pr],tab),R7)),pr) for pr in PAIRS)
        print('smallest relative coefficient in the pair check: %.3f at pair %s'%(float(w2[0]),w2[1]))
