"""Three arms and the small-support path argument. Python 3.10+, no packages."""
from itertools import combinations, product
from math import comb

def build(k):
    dims=[k//2-1,(k+1)//2-1,(k+1)//2-1]
    m=3+sum(d*(1<<d)//2 for d in dims)
    B=2*m+1
    H=B**sum(dims)
    val={0:0,1:H}
    edges=[]; faces=[]; chains=[]; arms=[]
    j=0
    for d in dims:
        units=[B**(j+i) for i in range(d)]
        j+=d
        nodes=[0]
        for a in range(1,1<<d):
            nodes.append(len(val))
            val[nodes[-1]]=sum(w for i,w in enumerate(units) if a>>i&1)
        ids={}; colors=[]
        for i,w in enumerate(units):
            colors.append(w)
            for a in range(1<<d):
                if not a>>i&1:
                    ids[a,i]=len(edges)
                    edges.append((nodes[a],nodes[a|(1<<i)],w))
        for i,h in combinations(range(d),2):
            for a in range(1<<d):
                if not (a>>i&1 or a>>h&1):
                    faces.append([ids[a,i],ids[a|(1<<i),h],ids[a|(1<<h),i],ids[a,h]])
        chains.append([ids[(1<<i)-1,i] for i in range(d)]+[len(edges)])
        colors.append(H-sum(units))
        edges.append((nodes[-1],1,colors[-1]))
        arms.append((nodes,colors))
    assert len(edges)==m and len(set(val.values()))==len(val)
    assert len(val)==sum(1<<d for d in dims)-1
    assert all(val[v]-val[u]==w for u,v,w in edges)
    colors=[w for nodes,ws in arms for w in ws]
    assert len(set(colors))==len(colors)
    basis=faces+[chains[0]+chain for chain in chains[1:]]
    piv={}
    for row in basis:
        assert len(row)<=k
        z=sum(1<<i for i in row)
        while z:
            h=z.bit_length()
            if h not in piv:
                piv[h]=z
                break
            z^=piv[h]
    assert len(piv)==m-len(val)+1
    return val,[(u,v,colors.index(w)) for u,v,w in edges],len(colors)

def check(k):
    val,E,h=build(k)
    adj=[[] for _ in val]
    for u,v,c in E:
        adj[u].append((v,c,1))
        adj[v].append((u,c,-1))
    r=(k-1)//2
    # Explore prefix-bounded walks. Stop on conflicting label vectors.
    # A first conflict would also prevent using this state compression.
    H=set()
    for s in val:
        seen={s:(0,)*h}
        todo=[s]
        while todo:
            u=todo.pop()
            for v,c,sign in adj[u]:
                w=list(seen[u]);w[c]+=sign;w=tuple(w)
                support=sum(1<<i for i,b in enumerate(w) if b)
                if support.bit_count()>r: continue
                if v in seen:
                    assert w==seen[v]
                else:
                    seen[v]=w;todo.append(v)
                if support.bit_count()==r: H.add(support)
    assert 2**(r-1)<=len(H)<=comb(len(val),2)
    # All binary colourings up to swapping the two colours.
    for red in range(1<<(h-1)):
        assert any(red&mask in (0,mask) for mask in H)
        if not red: continue
        def components(bit):
            labels=list(val)
            for u,v,c in E:
                if red>>c&1==bit:
                    a,b=labels[u],labels[v]
                    labels=[a if x==b else x for x in labels]
            return labels
        assert len(set(zip(components(0),components(1))))<len(val)
    return len(val),len(E),h,len(H),1<<(h-1)

if __name__=='__main__':
    print('k vertices edges directions supports colourings_up_to_swap')
    for k in range(3,12):
        print(k,*check(k),flush=True)
    for k in range(12,21): build(k)
    print('Size, differences, injectivity and rank also checked through k=20.')
