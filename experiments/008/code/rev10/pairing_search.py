import random, sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check_pairing44 import G, kernel, conds
from fractions import Fraction as Fr
random.seed(20261212)
def rq(): return Fr(random.randint(-9,9), random.randint(1,6))
hist={}
for trial in range(300):
    c=G(rq(),rq())
    if not c.nz(): continue
    anc=[G(0)]; ok=True
    for _ in range(3):
        u=G(rq(),rq())
        if not u.nz(): ok=False; break
        anc += [u, c/u]
    if not ok or len({(x.r,x.i) for x in anc})<7: continue
    # not collinear: check
    def col(p,q,r): return ((q-p)*(r-p).conj()).i==0
    if all(col(anc[0],anc[1],x) for x in anc[2:]): continue
    d=len(kernel(conds(anc),25)); hist[d]=hist.get(d,0)+1
print("kernel dimensions over random Gaussian-rational pairing configurations:",hist)
assert hist == {1: 295}, hist
print("OK: all 295 configurations have kernel dimension 1")
