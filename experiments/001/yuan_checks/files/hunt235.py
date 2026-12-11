
import random, itertools, sys
dims = (2,3,5)
vs = list(itertools.product(*[range(d) for d in dims]))
N = len(vs)
D = {}
for a in range(N):
    for b in range(N):
        D[a,b] = sum(abs(vs[a][i]-vs[b][i]) for i in range(3))
def length(p):
    return sum(D[p[i],p[i+1]] for i in range(N-1))
S = sum((N//d)*(d*d//2) for d in dims)
print("N=",N,"S=",S,"U(predicted)=",S-1)

best = -1; bestp = None
random.seed(1)
for restart in range(200):
    p = list(range(N)); random.shuffle(p)
    cur = length(p)
    T = 3.0
    for it in range(20000):
        if cur >= 141: break
        i,j = sorted(random.sample(range(N+1),2))
        if j-i < 2: continue
        q = p[:i] + p[i:j][::-1] + p[j:]
        l = length(q)
        if l >= cur or random.random() < pow(2.718, (l-cur)/max(T,1e-6)):
            p, cur = q, l
        T *= 0.9997
        if T < 0.05: T = 0.05
    if cur > best:
        best, bestp = cur, p[:]
    if best >= 141: break
print("best found:", best)
if best >= 141:
    print("path coords:", [vs[v] for v in bestp])
