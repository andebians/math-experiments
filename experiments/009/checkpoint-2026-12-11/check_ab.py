"""Compare the AB criterion with all edge colourings on ordered expansions."""
from functools import lru_cache
from collections import Counter

# A leaf is the empty tuple. In a nonleaf the factors in order are the
# two series pieces on the first arm followed by those on the second.
@lru_cache(None)
def tuples(total,parts):
    if parts==0:
        return ((),) if total==0 else ()
    return tuple((x,)+ys for i in range(total+1)
                 for x in blocks(i) for ys in tuples(total-i,parts-1))

@lru_cache(None)
def blocks(t):
    return tuples(t-1,4) if t else ((),)

def strong(T):
    return not T or (not (T[0] and T[1]) and not (T[2] and T[3])
                     and all(strong(x) for x in T))

def expand(tri):
    edges=[]
    n=3
    def add(T,s,t):
        nonlocal n
        if not T:
            edges.append((s,t))
            return
        for i in (0,2):
            w=n
            n+=1
            add(T[i],s,w)
            add(T[i+1],w,t)
    for i,T in enumerate(tri):
        add(T,i,(i+1)%3)
    return n,edges

def prime(n,edges):
    # A common pair in both component partitions survives any extension.
    single=tuple(1<<i for i in range(n))
    def merge(p,u,v):
        a,b=p[u],p[v]
        if a==b: return p
        return tuple(a|b if s==a or s==b else s for s in p)
    def visit(i,red,blue,used_blue):
        if i==len(edges): return used_blue
        u,v=edges[i]
        for flip in range(2 if i else 1):
            left,right=(blue,red) if flip else (red,blue)
            a,b=left[u],left[v]
            if a!=b and any((a>>x)&1 and right[x]&b for x in range(n)):
                continue
            changed=merge(left,u,v)
            if flip:
                if visit(i+1,red,changed,True): return True
            elif visit(i+1,changed,blue,used_blue): return True
        return False
    return not visit(0,single,single,False)

def tester(tmax):
    for t in range(tmax+1):
        cnt=Counter()
        for tri in tuples(t,3):
            n,E=expand(tri)
            assert n==3+2*t and len(E)==3+3*t
            predicted=() in tri and all(strong(x) for x in tri)
            actual=prime(n,E)
            assert actual==predicted,(tri,predicted,actual)
            cnt[actual]+=1
        print(n,sum(cnt.values()),cnt[True],flush=True)

if __name__=='__main__':
    tester(4)
