
import itertools
dims=(2,3,5)
vs=list(itertools.product(*[range(d) for d in dims]))
path=[(1,1,2),(0,2,3),(1,0,1),(0,2,2),(1,1,3),(0,0,0),(1,2,3),(0,0,1),(1,2,4),(0,1,0),(1,1,4),(0,2,1),(1,0,2),(0,1,3),(1,2,1),(0,0,4),(1,1,1),(0,0,3),(1,2,0),(0,0,2),(1,1,0),(0,2,4),(1,0,0),(0,1,4),(1,2,2),(0,1,1),(1,0,3),(0,2,0),(1,0,4),(0,1,2)]
assert len(set(path))==30 and set(path)==set(vs)
def X(v,i): return 2*v[i]-(dims[i]-1)
def W(v): return sum(abs(X(v,i)) for i in range(3))
def loss2(u,v): return W(u)+W(v)-2*sum(abs(u[i]-v[i]) for i in range(3))
k=sum(1 for d in dims if d%2==0)
S=sum((30//d)*(d*d//2) for d in dims)
L=sum(sum(abs(path[t][i]-path[t+1][i]) for i in range(3)) for t in range(29))
print("k =",k," S =",S," U =",S-1 if k==1 else None," length =",L)
print("W(start),W(end) =",W(path[0]),W(path[-1]),"  (Theorem 10a needs both == k =",k,")")
l2=[loss2(path[t],path[t+1]) for t in range(29)]
print("all loss2 zero:",all(x==0 for x in l2), " max loss2:",max(l2))
def cls(v):  # sign pattern on even coords, normalised by i0=0
    s=[1 if X(v,i)>0 else 0 for i in range(3) if dims[i]%2==0]
    return tuple(x^s[0] for x in s)
ch=sum(1 for t in range(29) if cls(path[t])!=cls(path[t+1]))
print("class changes:",ch,"  Theorem 10a needs 2^(k-1)-1 =",2**(k-1)-1)
print("distinct classes used:",len({cls(v) for v in path}),"of",2**(k-1))
