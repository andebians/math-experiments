"""Exhaust simple two-terminal series-parallel expressions by internal order."""
from functools import lru_cache
from collections import Counter
from check_ab import prime

# Edge (), series (1,...), parallel (2,...). Factor order retained in series.
@lru_cache(None)
def factors(total):
    if not total:
        return ((),)
    return tuple((x,)+tail for m in range(total)
                 for x in parallel(m) for tail in factors(total-m-1))

@lru_cache(None)
def series(n):
    return tuple((1,x)+tail for m in range(n) for x in parallel(m)
                 for tail in factors(n-m))

@lru_cache(None)
def arms(n):
    if not n:
        return ((),)
    return tuple((x,)+tail for m in range(1,n+1) for x in series(m)
                 for tail in arms(n-m) if not tail or x<=tail[0])

@lru_cache(None)
def parallel(n):
    if not n:
        return ((),)
    return tuple((2,)+edge+seq for seq in arms(n)
                 for edge in ((),((),)) if len(edge)+len(seq)>=2)

def expand(net):
    E=[(0,1)]
    n=2
    def add(T,s,t):
        nonlocal n
        if not T:
            E.append((s,t))
        elif T[0]==2:
            for X in T[1:]:
                add(X,s,t)
        else:
            for X in T[1:-1]:
                z=n
                n+=1
                add(X,s,z)
                s=z
            add(T[-1],s,t)
    add(net,0,1)
    return n,E

def reduced(n,E):
    # For each pole pair enumerate every union of bridges, including
    # a possible direct edge as a separate bridge.
    for s in range(n):
        for t in range(s+1,n):
            comp=[{i} for i in range(n) if i not in (s,t)]
            for u,v in E:
                if u in (s,t) or v in (s,t):
                    continue
                a,b=[next(c for c in comp if i in c) for i in (u,v)]
                if a!=b:
                    comp.remove(b)
                    a.update(b)
            parts=[]
            for c in comp:
                parts.append([(u,v) for u,v in E if u in c or v in c])
            if (s,t) in E or (t,s) in E:
                parts.append([(s,t)])
            for mask in range(1,(1<<len(parts))-1):
                H=[e for i,p in enumerate(parts) if mask>>i&1 for e in p]
                if len(H)>1 and prime(n,H):
                    return False
    return True

def block(T):
    if not T:
        return True
    return T[0]==2 and len(T)==3 and all(
        A and A[0]==1 and len(A)==3 and () in A[1:]
        and all(block(X) for X in A[1:]) for A in T[1:])

def test(limit):
    for n in range(3,limit+1):
        count=Counter()
        for seq in arms(n-2):
            T=seq[0] if len(seq)==1 else (2,)+seq
            v,E=expand(T)
            assert v==n and len(set(map(frozenset,E)))==len(E)
            predicted=T[0]==1 and len(T)==3 and all(block(X) for X in T[1:])
            actual=prime(v,E)
            minimal=actual and reduced(v,E)
            assert predicted==minimal,(T,E,actual,minimal)
            count[actual,minimal]+=1
        print(n,sum(count.values()),count[True,False]+count[True,True],
              count[True,True],flush=True)

if __name__=='__main__':
    test(9)
