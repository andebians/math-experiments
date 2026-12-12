"""Concrete boundary check and a finite check of the cycle combinatorics."""
from collections import Counter, defaultdict
from itertools import permutations, product


def multiply(a, b):
    return tuple(a[j] for j in b)


def even(a):
    return sum(x > y for i, x in enumerate(a) for y in a[i+1:]) % 2 == 0


def check_a5():
    group = [a for a in permutations(range(5)) if even(a)]
    assert len(group) == 60
    identity = tuple(range(5))
    order = {}
    for a in group:
        b = identity
        for n in range(1, 6):
            b = multiply(b, a)
            if b == identity:
                order[a] = n
                break
    assert Counter(order.values()) == {1: 1, 2: 15, 3: 20, 5: 24}
    commute = {a: {b for b in group if multiply(a,b) == multiply(b,a)}
               for a in group}
    # Direct product. Use only vertices of prime order.
    colour = {(a,b): max(order[a],order[b]) for a,b in product(group, repeat=2)
              if (order[a] == order[b] > 1 or (order[a] == 1) != (order[b] == 1))}
    classes = defaultdict(list)
    for (a,b), p in colour.items():
        nbr = frozenset((c,d) for c in commute[a] for d in commute[b]
                        if (c,d) in colour and colour[c,d] != p)
        classes[p,nbr].append((a,b))
    isolated = {p:len(xs) for (p,S),xs in classes.items() if not S}
    assert isolated == {2:225, 3:400, 5:576}
    active = [(p,S,X) for (p,S),X in classes.items() if S]
    assert len(active) == 6
    adj = []
    for p,S,X in active:
        assert all(set(Y) <= S or S.isdisjoint(Y) for _,_,Y in active)
        js = [i for i,(_,_,Y) in enumerate(active) if Y[0] in S]
        assert len(js) == 2 and {active[i][0] for i in js} == {2,3,5}-{p}
        adj.append(js)
    walk = [0]
    for _ in range(5):
        walk.append(next(j for j in adj[walk[-1]] if j not in walk))
    assert 0 in adj[walk[-1]]
    assert all(len(active[i][2]) == {2:15,3:20,5:24}[active[i][0]] for i in walk)
    print('A5 x A5:',len(group)**2,'elements. Isolates by prime:',isolated)
    print('Cycle (prime, size):',[(active[i][0],len(active[i][2])) for i in walk])


def check_cycles():
    for n in range(6, 61, 3):
        def adjacent(x,y):
            return (x-y) % n in {1,n-1}
        for x in range(n):
            if n >= 9:
                assert len({x%n,(x+3)%n,(x+6)%n}) == 3
                # Choose a non-neighbour whose next neighbour also misses x.
                y,z = (x+4)%n,(x+5)%n
                assert len({x%3,y%3,z%3}) == 3
                assert adjacent(y,z) and not adjacent(x,y) and not adjacent(x,z)
            else:
                # A primary element centralising both opposite neighbourhoods
                # must be adjacent to every vertex of a different colour there.
                required = [(x+i)%6 for i in (-1,1,2,4)]
                assert not any(all(t%3 == j%3 or adjacent(t,j) for j in required)
                               for t in range(6))
    print('Cycle index checks: lengths 6,9,...,60 OK')


def check_paths():
    for n in range(5,31):
        for i in range(n-4):
            def possible(required):
                return {x for x in range(n) if all(
                    x%3 == j%3 or abs(x-j) == 1 for j in required)}
            assert possible([i+1,i+2,i+4]) == {i+1}
            assert possible([i,i+2,i+3]) == {i+3}
    print('Five-class intersection checks on paths of sizes 5 through 30 OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_a5()
    check_cycles()
    check_paths()
