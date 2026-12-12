"""Sparse wedges, square propagation, cycle rank, and connectivity. Python 3.10+."""
from check_arms import components_injective

def sparse(d):
    E=[]
    for i in range(d):
        b=1<<i
        E += [(x+b,y+b,j) for x,y,j in E]
        E += [((1<<j)-1,b+(1<<j)-1,i) for j in range(i+1)]
    return E

def test_cube(d):
    E=sparse(d)
    assert len(E)==2*(1<<d)-d-2
    idx={(x,j):i for i,(x,y,j) in enumerate(E)}
    assert len(idx)==len(E)
    up=set();down=set()
    for x,y,j in E:
        assert 0<=x<y<1<<d and x^y==1<<j
        up.add(x);down.add(y)
    assert len(up)==len(down)==(1<<d)-1
    root=list(range(len(E)))
    def rep(i):
        while i!=root[i]:
            root[i]=root[root[i]]
            i=root[i]
        return i
    faces=0
    for x,y,j in E:
        for i in range(j):
            if (x,i) in idx and (y,i) in idx and (x^(1<<i),j) in idx:
                faces+=1
                for l,r in [((x,i),(y,i)),((x,j),(x^(1<<i),j))]:
                    root[rep(idx[l])]=rep(idx[r])
    assert len({rep(i) for i in range(len(E))})==d
    assert faces==len(E)-(1<<d)+1
    return faces

def test_wedge(k):
    a,b=k//2,(k-1)//2
    n=(1<<a)+(1<<b)-1
    def right(v): return (1<<a)-1+v if v else 0
    E=[(x,y) for x,y,_ in sparse(a)]
    E.extend((right(x),right(y)) for x,y,_ in sparse(b))
    E.append(((1<<a)-1,n-1))
    assert len(E)==2*n-k
    if k<=6:
        for mask in range(1,1<<(len(E)-1)):
            assert not components_injective(n,E,mask)
    return n,len(E)

if __name__=='__main__':
    for d in range(1,14):
        test_cube(d)
    for k in range(3,18):
        print(k,*test_wedge(k))
