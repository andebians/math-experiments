"""Check projection views of two genuine exponent-42 groups. Python 3.10+."""
from collections import Counter
from itertools import product
from math import lcm
from nine import P, representatives
from branches import inspect

AXIS = {2:21, 3:28, 7:36}


def multiply168(x,y):
    # ((F2^2 x C7) semidirect C3) x C2. C3 cycles nonzero vectors
    # and doubles mod 7. Integers 0..3 encode vectors, addition by XOR.
    a,b,c,d = x
    u,v,w,z = y
    return (a ^ ((u-1+c)%3+1 if u else 0),
            (b+2**c*v)%7, (c+w)%3, d^z)


def multiply84(x,y):
    # Dihedral groups of orders 14 and 6, in direct product.
    a,b,c,d = x
    u,v,w,z = y
    return ((a+(-1)**b*u)%7, b^v, (c+(-1)**d*w)%3, d^z)


def table(points,mul):
    one = (0,0,0,0)
    powers = {x:[one] for x in points}
    for x, row in powers.items():
        for _ in range(42):
            row.append(mul(row[-1],x))
        assert row[-1] == one and row[1] == x
    order = {x:row.index(one,1) for x,row in powers.items()}
    assert lcm(*order.values()) == 42 and 42 not in order.values()
    colour = {x:d for x,d in order.items() if d in P}
    nbr = {x:{y for y in colour if colour[y]!=colour[x] and mul(x,y)==mul(y,x)}
           for x in colour}
    return powers, colour, nbr


def run(sizes,mul):
    pts = list(product(*(range(i) for i in sizes)))
    one = pts[0]
    assert all(mul(one,x) == mul(x,one) == x for x in pts)
    idx = {x:i for i,x in enumerate(pts)}
    M = [[idx[mul(x,y)] for y in pts] for x in pts]
    for row in M:
        for j,r in enumerate(M):
            left = M[row[j]]
            assert all(left[k] == row[z] for k,z in enumerate(r))
    powers, colour, graph = table(pts,mul)
    classes,families,keys = inspect(colour,graph)
    assert classes == (4 if len(pts)==168 else 5)
    assert families == (3 if len(pts)==168 else 4)
    views = dict(representatives())
    centres, middle = [], []
    for k in P:
        i,j = sorted(set(P)-{k})
        a,b = views['weight',k]
        assert (a,b) == (AXIS[i],AXIS[j])
        W = Counter((row[a],row[b]) for row in powers.values())
        edges = {(x,y) for x,y in W if x!=one and y!=one}
        assert edges == {(x,y) for x in colour if colour[x]==i
                         for y in graph[x] if colour[y]==j}
        if edges:
            # There is only one contact per nonempty colour pair here.
            left = {x for x,y in edges}
            right = {y for x,y in edges}
            a_deg = {x:W[x,one]-1 for x in left}
            b_deg = {y:W[one,y]-1 for y in right}
            if max(a_deg.values()) and max(b_deg.values()):
                middle.append(k)
                used = []
                for deg in (a_deg,b_deg):
                    ends = {x:{y for y in graph[x] if colour[y]==k} for x in deg}
                    union = set().union(*ends.values())
                    assert len(union) == max(deg.values())
                    assert all(len(ends[x]) == deg[x] for x in deg)
                    assert all(X<=Y or Y<=X for X in ends.values() for Y in ends.values())
                    used.append(union)
                assert used[0].isdisjoint(used[1])
                assert sorted(map(len,used)) == [3,7]
                assert set.union(left,right,*used) == {x for x in graph if graph[x]}

        a,b = views['cut',k]
        # Sixth iterate deletes k and undoes all surviving unit actions.
        pairs = {(row[a],row[pow(b,6,42)]) for row in powers.values()}
        observed = {(x,y) for x,y in pairs if x!=one and y!=one}
        assert observed == {(x,y) for x in colour if colour[x]==k for y in graph[x]}
        tags = {}
        for x,y in observed:
            period = next(t for t in range(1,7) if powers[y][pow(b,t,42)] == y)
            tag = {1:2,2:3,3:7}[period]
            assert tag == colour[y]
            tags[y] = tag
        # Count colours within each connected component, not across the cut.
        pending = {x for edge in observed for x in edge}
        both = 0
        while pending:
            component = {pending.pop()}
            while True:
                old = len(component)
                for x,y in observed:
                    if x in component or y in component:
                        component.update((x,y))
                if len(component)==old:
                    break
            pending -= component
            both += len({tags[y] for y in component if y in tags}) == 2
        if both:
            assert both == 1
            centres.append(k)
            if len(pts)==168:
                assert len(observed) == 98
                assert set.union(*({x,y} for x,y in observed)) == set(colour)
    print(len(pts),'classes',classes,'families',families,'middle missing colour',middle,
          'two-sided cuts',centres)
    assert (middle,centres) == (([],[2]) if len(pts)==168 else ([2],[3,7]))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run((4,7,3,2),multiply168)
    run((7,2,3,2),multiply84)
