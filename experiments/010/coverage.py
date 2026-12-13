"""Reconstruct Theorem B graphs from just two maps and an integer."""
from collections import Counter
from pathlib import Path
from random import Random
import sys
from extended import orders,read


def decode(proj,L,w):
    # No point names, order data or other powers are supplied.
    u,face = set(proj),set(L)
    identity, = u & face
    fixed = {x for x in face if L[x]==x}
    moving = face-fixed
    if len(moving)==w-1:
        kind = 'empty'
    elif len(moving)==len(fixed)*(w-1):
        kind = 'full'
    else:
        return None
    neighbours = {x:set() for x in face}
    for a,b in zip(proj,L):
        neighbours[L[b]].add(a)
    def counts(side):
        return Counter(frozenset(neighbours[x]) for x in side)
    fixed_types = counts(fixed)
    moving_types = counts(moving)
    # Every true third-axis type occurs among moving columns (second point 1).
    recovered = Counter()
    for S in sorted(moving_types,key=len,reverse=True):
        b = sum(k for R,k in moving_types.items() if S<=R)
        a = sum(k for R,k in fixed_types.items() if S<=R)
        if kind=='full':
            assert a and b%a==0
            b //= a
        b -= sum(k for R,k in recovered.items() if S<R)
        assert b>=0
        if b:
            recovered[S] = b
    assert sum(recovered.values())==w-1
    return kind,identity,u,fixed,{x:neighbours[x] for x in fixed},recovered


def check(g,idx,rng):
    i,j,k = idx
    P = (21,28,36)
    a = g.power(P[i])
    b = g.power((P[j]-P[k])%42)
    labels = list(range(len(a)))
    rng.shuffle(labels)
    def rename(row):
        R = [None]*len(row)
        for x,y in enumerate(row):
            R[labels[x]] = labels[y]
        return R
    result = decode(rename(a),rename(b),len(set(g.power(P[k]))))
    # Only now consult the actual graph. Compare all three labelled relations,
    # allowing an arbitrary permutation within each recovered third-axis type.
    U,V,W = [g.axes[t] for t in idx]
    edges = sum(len(g.adj[v]&W) for v in V)
    expected = 'empty' if not edges else 'full' if edges==len(V)*len(W) else None
    if result is None:
        assert expected is None
        return None
    kind,zero,first,second,columns,rest = result
    assert kind==expected and zero==labels[g.zero]
    assert first=={labels[x] for x in U}|{zero}
    assert second=={labels[x] for x in V}|{zero} and columns[zero]==first
    def profile(x):
        return frozenset({labels[y] for y in g.adj[x]&U}|{zero})
    assert all(columns[labels[x]]==profile(x) for x in V)
    assert rest==Counter(profile(x) for x in W)
    return kind


def main(directory):
    rng = Random(42)
    totals = Counter()
    print('order groups covered mixed 37full 37empty 27full 27empty 23full 23empty')
    for n in orders():
        _,data = read(directory/f'order{n}.txt',n)
        row = Counter()
        for g in data.values():
            kinds = [check(g,idx,rng) for idx in [(0,1,2),(1,0,2),(2,0,1)]]
            row['covered' if any(kinds) else 'mixed']+=1
            for j,kind in enumerate(kinds):
                row[j,kind]+=1
        totals.update(row)
        show(n,row)
    show('total',totals)


def show(name,row):
    print(name,row['covered']+row['mixed'],row['covered'],row['mixed'],
          *(row[j,k] for j in range(3) for k in ('full','empty')))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main(Path(sys.argv[1]))
