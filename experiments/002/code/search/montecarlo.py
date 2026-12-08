# Independent numerical stress test of the certified claim at random REAL points of the sector
# (exact rational arithmetic, all 3^9 distributions): rows and columns must be the only minimisers.
import random, itertools
from fractions import Fraction as Fr
M=[1367,277,87,107,1877,193,238,61,2273]; B=[59,1,-1,-1,65,1,1,-1,71]
random.seed(12345)
ASG=list(itertools.product(range(3),repeat=9))
rowsA=tuple(i for i in range(3) for j in range(3)); colsA=tuple(j for i in range(3) for j in range(3))
def canon(a):
    m={}; out=[]
    for v in a:
        if v not in m: m[v]=len(m)
        out.append(m[v])
    return tuple(out)
worst=None
for trial in range(300):
    s=Fr(random.choice([1,1,1,2,3,5,10,100]))*(1+Fr(random.randint(0,1000),1000)*random.choice([0,1]))
    if trial%3==0: t=random.choice([Fr(-49,10),Fr(19,20),Fr(-49,10)+Fr(1,10**6),Fr(19,20)-Fr(1,10**6)])
    else: t=Fr(-49,10)+Fr(random.randint(0,10**6),10**6)*(Fr(19,20)+Fr(49,10))
    u=t*s
    v=[M[k]*s+B[k]*u for k in range(9)]
    F=lambda x:x[0]*x[1]+x[0]*x[2]+x[1]*x[2]
    F0=F([v[0]*v[1]*v[2],v[3]*v[4]*v[5],v[6]*v[7]*v[8]])
    assert F0==F([v[0]*v[3]*v[6],v[1]*v[4]*v[7],v[2]*v[5]*v[8]])
    mn=None
    for a in ASG:
        c=canon(a)
        if c==rowsA or c==colsA: continue
        x=[Fr(1),Fr(1),Fr(1)]
        for k in range(9): x[a[k]]*=v[k]
        f=F(x)
        assert f>F0, ("VIOLATION",s,t,a)
        r=f/F0-1
        if mn is None or r<mn: mn=r
    if worst is None or mn<worst[0]: worst=(mn,s,t)
print("300 random real points (incl. sector endpoints, s=1): no violation; smallest relative gap %.3e at s=%s, t=%s"%(float(worst[0]),worst[1],worst[2]))
