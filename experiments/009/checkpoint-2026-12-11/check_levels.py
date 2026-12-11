"""Regression tests for two antipodally joined cubes. Run python3 check_levels.py."""
from itertools import combinations, combinations_with_replacement
from math import gcd

def cube(d):
    for mask in range(1<<d):
        for i in range(d):
            if not mask>>i&1:
                yield mask,mask|(1<<i),i

def build(k):
    p=k//2
    dims=(p,k-p)
    m=sum(d*2**(d-1) for d in dims)
    B=2*m+1
    t=[B**i for i in range(k-1)]
    t.append(-sum(t))
    edges=[]; faces=[]; path=[]; values={}; copies=[]
    for h,d in enumerate(dims):
        off=h*p
        vertices=[]
        for a in range(1<<d):
            v=0 if not a else 1 if a==(1<<d)-1 else (h,a)
            vertices.append(v)
            z=(-1)**h*sum(t[off+i] for i in range(d) if a>>i&1)
            assert values.setdefault(v,z)==z
        copies.append(vertices)
        ids={}
        for a,b,i in cube(d):
            ids[a,i]=len(edges)
            edges.append((vertices[a],vertices[b],off+i))
            assert values[vertices[b]]-values[vertices[a]]==(-1)**h*t[off+i]
        path += [ids[(1<<i)-1,i] for i in range(d)]
        for i,j in combinations(range(d),2):
            for a in range(1<<d):
                if not (a>>i&1 or a>>j&1):
                    faces.append([ids[a,i],ids[a,j],ids[a|(1<<i),j],ids[a|(1<<j),i]])
    assert len(set(values.values()))==len(values)==sum(2**d for d in dims)-2
    assert len({frozenset((a,b)) for a,b,i in edges})==len(edges)==m
    # Check all nonconstant binary direction colourings and their collision.
    for mask in range(1,(1<<k)-1):
        a=mask%2**p; b=mask>>p
        assert copies[0][a]!=copies[1][b]
        for side,z in enumerate((a,b)):
            for diff,colour in ((z,1),((1<<dims[side])-1-z,0)):
                assert all((mask>>(side*p+i)&1)==colour for i in range(dims[side]) if diff>>i&1)
    pivots={}
    for face in faces+[path]:
        z=sum(1<<i for i in face)
        while z:
            j=z.bit_length()-1
            if j not in pivots:
                pivots[j]=z
                break
            z^=pivots[j]
    assert len(pivots)==m-len(values)+1
    return values,edges,len(pivots)

def cycles(values,edges,k):
    # Enumerate each undirected simple cycle once, then all edge subsets.
    rank={v:i for i,v in enumerate(values)}
    adj={v:[] for v in values}
    for a,b,i in edges:
        adj[a].append((b,i));adj[b].append((a,i))
    def walk(s,path,terms):
        u=path[-1]
        for v,i in adj[u]:
            more=terms+[(values[v]-values[u],i)]
            if v==s and len(path)>=3 and rank[path[1]]<rank[u]:
                yield more
            elif rank[v]>rank[s] and v not in path:
                yield from walk(s,path+[v],more)
    count=0
    for s in values:
        for terms in walk(s,[s],[]):
            count+=1
            assert sum(z for z,i in terms)==0
            for mask in range(1,1<<(len(terms)-1)): # complement gives same test
                sums=[0]*k
                for j,(z,i) in enumerate(terms):
                    if mask>>j&1: sums[i]+=z
                if sum(sums)==0:
                    assert all(sums) or not any(sums)
    return count

def quotient(v):
    p=len(v)//2
    left,right=v[:p],[-a for a in v[p:]]
    sets=[]; collapsed=0
    for w in (left,right):
        z=[sum(a for i,a in enumerate(w) if b>>i&1) for b in range(1<<len(w))]
        sets.append(set(z))
        for i,j in combinations(range(len(w)),2):
            for b in range(len(z)):
                if b>>i&1 or b>>j&1: continue
                a,c,d,e=(z[b|u] for u in (0,1<<i,1<<j,(1<<i)|(1<<j)))
                assert a!=e
                if c==d:
                    assert e-a==2*w[i]==2*w[j]
                    collapsed+=1
    assert sets[0]&sets[1]=={0,sum(left)}
    return collapsed

if __name__=='__main__':
    print('k vertices edges rank cycles_checked')
    for k in range(3,15):
        vs,es,r=build(k)
        print(k,len(vs),len(es),r,cycles(vs,es,k) if k<=6 else '-')
    tested=folds=0
    for k in range(4,9):
        for j in range(1,k//2+1):
            for neg in combinations_with_replacement(range(1,7),k-j):
                for pos in combinations_with_replacement(range(1,7),j):
                    if sum(pos)!=sum(neg) or gcd(*pos,*neg)!=1: continue
                    v=list(pos)+[-x for x in neg]
                    if any(sum(c)==0 for r in range(2,k//2+1) for c in combinations(v,r)): continue
                    tested+=1
                    folds+=quotient(v)
    print('quotient cases',tested,'collapsed squares',folds)
