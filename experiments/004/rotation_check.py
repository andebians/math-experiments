"""Direct checks for the two S3 rotation examples over F7. No dependencies."""
from itertools import product
from collections import Counter
from functools import lru_cache

V = list(product(range(7), repeat=4))
B = list(product(range(3), range(2), range(2), range(3)))
zero = (0,)*4


def add(x, y):
    return tuple((a+b) % 7 for a,b in zip(x,y))


def neg(x):
    return tuple(-a % 7 for a in x)


def bmul(h, k):
    r,s,l,c = h
    a,b,j,d = k
    return ((r+(-1)**s*a) % 3, s^b, l^j, (c+d) % 3)


@lru_cache(None)
def coeff(h, mixed, active):
    r,s,l,c = h
    return tuple((-1)**(l*active) * 2**((j*r + e*c) % 3) % 7
                 for e in (1, -1 if mixed else 1) for j in (1,-1))


def action(h, x, mixed, active):
    return tuple(a*x[i^h[1]] % 7 for i,a in enumerate(coeff(h,mixed,active)))


def flip(x):
    return x[:2]+(x[3],x[2])


def kernel_map(x):
    # Swap axes of the second plane, fixing all vectors with two nonzero entries.
    return x if x[2]*x[3] else flip(x)


def mul(x,y,mixed,active):
    u,h = x
    v,k = y
    return (add(u,action(h,v,mixed,active)), bmul(h,k))


def power(x,n,mixed,active):
    out = (zero,zero)
    while n:
        if n % 2:
            out = mul(out,x,mixed,active)
        n //= 2
        if n:
            x = mul(x,x,mixed,active)
    return out


def check(active):
    # Build the witness in ordinary (vector, complement) coordinates.
    f = {}
    for h in B:
        r,s,l,c = h
        swap = r != 0 and not s
        differences = {}
        fixed = []
        for u in V:
            hu = action(h,u,False,active)
            if u == hu:
                fixed.append(u)
            v = flip(u) if swap else u
            diff = add(u,neg(hu))
            image = add(v,neg(action(h,v,True,active)))
            assert differences.setdefault(diff,image) == image
        for x,y in differences.items():
            for z in fixed:
                f[add(x,z),h] = (add(y,kernel_map(z)),h)
    assert len(f) == len(set(f.values())) == len(V)*len(B)
    exps = (35,36) if active else (2,3,7)
    for x,y in f.items():
        for t in exps:
            assert f[power(x,t,False,active)] == power(y,t,True,active)
    print('L active', active, 'bijection', len(f), 'powers', exps)


def graph(mixed):
    # A d-element above h (d=2,3) is encoded by a coset u+Fix(h).
    # Inverted index of cosets over each point avoids a full Cartesian product.
    involutions = [h for h in B if h != zero and bmul(h,h) == zero]
    thirds = [h for h in B if h != zero and bmul(bmul(h,h),h) == zero]
    def vertex(h,u):
        return (h,add(u,neg(action(h,u,mixed,True))))
    edges = set()
    for h in involutions:
        for k in thirds:
            if bmul(h,k) == bmul(k,h):
                edges.update((vertex(h,u),vertex(k,u)) for u in V)
    left, right = Counter(a for a,b in edges), Counter(b for a,b in edges)
    assert Counter(left.values()) == {8:2401,98:294}
    assert Counter(right.values()) == {7:4802,1:4802,49:196}
    print('mixed', mixed, 'edges', len(edges), 'degree counts OK')


def patterns(mixed):
    # Normalise slopes 1,2,3 to zero, infinity, one by a fractional linear map.
    # f(t) = (t-1)/(2(t-2)), so f(0)=2 and f(infinity)=4 modulo 7.
    slopes = [(i,i) for i in range(1,7)]
    slopes += [(0,None),(None,0)] if mixed else [(0,0),(None,None)]
    def norm(t):
        if t is None:
            return 4
        if t == 2:
            return None
        return ((t-1)*pow(2*(t-2),-1,7)) % 7
    out = [(norm(a),norm(b)) for a,b in slopes]
    assert sum(a != b for a,b in out) == 2*int(mixed)
    print('normalised slopes',out)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for flag in (False,True):
        check(flag)
        graph(flag)
        patterns(flag)
