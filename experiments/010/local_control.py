"""A 5376-state non-group control with the local congruences. Python 3.10+."""
from itertools import combinations, product
from nine import P, PAIRS, graph, components

N = 43
copies = {2: 1, 3: 7, 7: 1}


def coefficients(p):
    return [(k, a) for k in range(copies[p]) for a in range(1, p)]


def build(split):
    ends = (0, 21, N) if split else (0, N)
    sigma = [(i+1 if i+1 < hi else lo)
             for lo, hi in zip(ends, ends[1:]) for i in range(lo, hi)]
    skeleton, states = [], [()]
    for p in P:
        for i in range(N):
            skeleton.append(((p,i,1),))
            states.extend(((p,i,k,a),) for k,a in coefficients(p))
    for p,q in combinations(P,2):
        for i in range(N):
            j = sigma[i] if (p,q) == (2,7) else i
            skeleton.append(((p,i,1),(q,j,1)))
            states.extend(((p,i,k,a),(q,j,l,b))
                          for (k,a),(l,b) in product(coefficients(p), coefficients(q)))
    edge = graph(skeleton)
    assert components(skeleton,edge) == ([63,66] if split else [129])
    assert len(set(states)) == len(states) == 5376
    for p in P:
        # Close the full p-axis under intersections with all neighbourhoods.
        family = {frozenset(range(N))}
        for q in P:
            if q != p:
                for i in range(N):
                    family |= {s & {edge[q,i,p]} for s in family}
        assert all((len(s)*len(coefficients(p))+1) % p == 0 for s in family if s)
    return edge, states


def apply(x,t):
    return tuple((p,i,k,a*t % p) for p,i,k,a in x if a*t % p)


def check():
    nx,X = build(False)
    ny,Y = build(True)
    for states in (X,Y):
        divisors = (2,3,6,7,14,21)
        roots = [sum(not apply(x,d) for x in states) for d in divisors]
        assert roots == [44,603,1248,259,560,4473]
        assert all(c%d==0 for c,d in zip(roots,divisors))
    target = set(Y)
    checked = set()
    for t,u in PAIRS:
        # The same relabelling works for all units with a fixed deletion pattern.
        key = tuple(tuple(v % p != 0 for p in P) for v in (t,u))
        if key in checked:
            continue
        checked.add(key)
        needs = {(p,q) for p in P for q in P if any(v%p and not v%q for v in (t,u))}
        perm = {}
        for p in P:
            if p in perm:
                continue
            perm[p] = list(range(N))
            stack = [p]
            while stack:
                a = stack.pop()
                for b in P:
                    if b not in perm and (a,b) in needs and (b,a) in needs:
                        perm[b] = [ny[a,perm[a][nx[b,i,a]],b] for i in range(N)]
                        stack.append(b)
        f = {():()}
        for x in X[1:]:
            p,i,k,a = x[0]
            h = perm[p][i]
            if len(x) == 1:
                f[x] = ((p,h,k,a),)
                continue
            q,j,l,b = x[1]
            if (q,p) in needs:
                h = ny[q,perm[q][j],p]
            f[x] = ((p,h,k,a),(q,ny[p,h,q],l,b))
        assert set(f.values()) == target
        assert all(f[apply(x,v)] == apply(f[x],v) for x in X for v in (t,u))
    print(len(X), 'states,', len(checked), 'ordered retention patterns, 129 versus 63+66')


if __name__ == '__main__':
    check()
