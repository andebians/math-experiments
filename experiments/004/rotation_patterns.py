"""Finite checks for Sections 1-3 of rotation-reconstruction.md. Python 3.10+."""
from collections import Counter
from itertools import product
from random import Random

L = range(4)
C = list(product(range(3), repeat=2))
B = list(product(range(3), range(2), L, C))
Random(41).shuffle(B)
ALL = (1 << len(B))-1


def mask(predicate):
    return sum(1 << i for i,h in enumerate(B) if predicate(*h))


TAG = mask(lambda r,s,l,c: c == (0,0) and (s or not r))
CENTRE = mask(lambda r,s,l,c: not (r or s) and c == (0,0))


def odd(X):
    n = X.bit_count()
    assert n
    while n % 2 == 0:
        n //= 2
    return n


def subset(X, Y):
    return X & Y == X


def dot(mu,c):
    return sum(x*y for x,y in zip(mu,c)) % 3


def bit(a,l):
    return (a & l).bit_count() % 2


def line(eta,mu):
    return mask(lambda r,s,l,c: not bit(eta,2*l+s) and not dot(mu,c))


def plane(a,mu):
    # Determine each row's fixed directions by direct matrix application.
    axes = [(1,i) for i in range(7)] + [(0,1)]
    fixes = []
    for x,y in axes:
        def invariant(r,s,l,c):
            u,v = (y,x) if s else (x,y)
            z = (-1)**bit(a,l)*pow(2,dot(mu,c),7)
            return (z*pow(2,r,7)*u % 7,z*pow(2,-r,7)*v % 7) == (x,y)
        fixes.append(mask(invariant))
    P = ALL
    for T in fixes:
        P &= T
    return P, [T for T in fixes if T != P]


def check(planes, lines):
    coeff = Counter(lines)
    for P,axes in planes:
        coeff[P] += 2-len(axes)
        coeff.update(axes)
    # Check the dimension decomposition on every intersection of patterns.
    closure = {ALL}
    for K in coeff:
        closure |= {S & K for S in closure}
    for S in closure:
        actual = sum(subset(S,T) for T in lines)
        for P,axes in planes:
            actual += 2 if subset(S,P) else int(any(subset(S,T) for T in axes))
        assert actual == sum(w for K,w in coeff.items() if subset(S,K))
    # From this point classification uses only the patterns, weights and tag.
    neg = [K for K,w in coeff.items() if w < 0]
    pos = [K for K,w in coeff.items() if w > 0]
    refl = [T for T in pos if any(odd(T & P) == odd(T) for P in neg)]
    assert Counter({T:coeff[T] for T in refl}) == Counter(
        T for P,axes in planes for T in axes if subset(T & TAG, CENTRE) is False)
    big = max(neg,key=lambda P:(P & TAG).bit_count())
    K = big & TAG
    if K.bit_count() == len(L):
        central = K
    else:
        union = K
        for T in refl:
            if subset(K,T):
                union |= T & TAG
        central = K | (TAG & ~union)
    assert central == CENTRE
    residue = Counter()
    for T in pos:
        if T in refl:
            continue
        matching = [P for P in neg if odd(P)*3 == len(C)
                    and odd(T) == len(C) and odd(P & T) == odd(P)]
        if matching:
            P, = matching
            residue[T & TAG,P] += coeff[T]
        else:
            residue[T & TAG,T] += coeff[T]
    for P in neg:
        if odd(P)*3 == len(C):
            assert coeff[P] % 3 == 0
            residue[central,P] -= 2*(-coeff[P]//3)
    # Only for validation, read the original central ternary coordinates.
    Crows = mask(lambda r,s,l,c: not s and not l and not r)
    recovered = Counter()
    for (binary, representative), multiplicity in residue.items():
        recovered[binary, representative & Crows] += multiplicity
    assert recovered == Counter((T & TAG,T & Crows) for T in lines)
    print(len(planes), 'planes,',len(lines),'lines,',len(closure),'intersections: OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    zero = (0,0)
    forms = [zero,(0,1),(1,0),(1,1),(1,2)]
    lines = [line(e,u) for e in range(8) for u in forms]
    binary = [plane(a,zero) for a in (1,2,3)]
    ternary = [plane(0,u) for u in forms[1:]]
    check(binary,lines)
    check(ternary,lines)
    check(binary+ternary+[plane(0,zero),plane(0,(2,0))],lines*2)
