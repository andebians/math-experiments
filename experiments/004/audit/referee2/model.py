"""The groups Q_G, Q_H, G_B, H_B built literally from the definitions of Section 3 of the note
(second-round referee; independent of the package code).

K0 = <c> x <k1> x <k2> = C4 x C2 x C2, elements c^i k1^j1 k2^j2 stored as (i mod 4, j1 mod 2, j2 mod 2).
tau_G : c -> c k1, k1 -> k1, k2 -> k2 c^2 ;  tau_H : c -> c, k1 -> k1, k2 -> k2 k1   (images of generators,
extended as homomorphisms; the program checks that they are automorphisms of order 2).
Q = K0 x| <tau>, element (k, e) = k tau^e, product (k, e)(k', e') = (k tau^e(k'), e + e').
s1(c^i k1^j1 k2^j2 tau^e) = (-1)^i, s2(...) = (-1)^(i+e).
G_B = A x| Q, A = B x B, q.(a1, a2) = (s1(q) a1, s2(q) a2), (a; q)(a'; q') = (a + q.a'; q q').
B is given by a list of cyclic orders (e.g. [3] or [3, 3]).
"""
import itertools


def k0_mul(x, y):
    return ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2)


def k0_pow(x, n):
    return ((x[0] * n) % 4, (x[1] * n) % 2, (x[2] * n) % 2)


K0 = [(i, j1, j2) for i in range(4) for j1 in range(2) for j2 in range(2)]
ONE_K = (0, 0, 0)
C, K1, K2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)


def make_aut(img_c, img_k1, img_k2):
    def phi(x):
        i, j1, j2 = x
        return k0_mul(k0_mul(k0_pow(img_c, i), k0_pow(img_k1, j1)), k0_pow(img_k2, j2))
    return phi


TAU = {
    'G': make_aut(k0_mul(C, K1), K1, k0_mul(K2, k0_pow(C, 2))),
    'H': make_aut(C, K1, k0_mul(K2, K1)),
}


def check_aut(phi):
    # well defined: images of generators satisfy the defining relations of K0 (orders 4, 2, 2; K0 abelian)
    imgs = [phi(C), phi(K1), phi(K2)]
    assert k0_pow(imgs[0], 4) == ONE_K and k0_pow(imgs[1], 2) == ONE_K and k0_pow(imgs[2], 2) == ONE_K
    hom = all(phi(k0_mul(x, y)) == k0_mul(phi(x), phi(y)) for x in K0 for y in K0)
    bij = len(set(phi(x) for x in K0)) == 16
    invol = all(phi(phi(x)) == x for x in K0)
    return hom and bij and invol


def make_Q(v):
    tau = TAU[v]
    elems = [(k, e) for k in K0 for e in range(2)]

    def mul(x, y):
        (k, e), (k2, e2) = x, y
        kk = tau(k2) if e else k2
        return (k0_mul(k, kk), (e + e2) % 2)
    return elems, mul, (ONE_K, 0)


def s1(q):
    return -1 if q[0][0] % 2 else 1


def s2(q):
    return -1 if (q[0][0] + q[1]) % 2 else 1


def qtype(q):
    return (s1(q), s2(q))


def make_G(v, Bord):
    Qel, qmul, qone = make_Q(v)
    Bel = list(itertools.product(*[range(m) for m in Bord]))
    zeroB = tuple(0 for _ in Bord)

    def badd(x, y):
        return tuple((a + b) % m for a, b, m in zip(x, y, Bord))

    def bscal(s, x):
        return tuple((s * a) % m for a, m in zip(x, Bord))

    def act(q, a):
        return (bscal(s1(q), a[0]), bscal(s2(q), a[1]))

    elems = [((a1, a2), q) for a1 in Bel for a2 in Bel for q in Qel]

    def mul(x, y):
        (a, q), (b, r) = x, y
        qb = act(q, b)
        return ((badd(a[0], qb[0]), badd(a[1], qb[1])), qmul(q, r))
    one = ((zeroB, zeroB), qone)
    return elems, mul, one, dict(Bel=Bel, Qel=Qel, qmul=qmul, qone=qone, badd=badd, bscal=bscal, zeroB=zeroB)


def table(elems, mul):
    idx = {x: i for i, x in enumerate(elems)}
    T = [[idx[mul(x, y)] for y in elems] for x in elems]
    return idx, T


def powers_from_table(T, e, N):
    """P[t][x] = x^t for t = 0..N-1 (indices), computed by repeated multiplication from the table."""
    n = len(T)
    P = [[e] * n]
    for t in range(1, N):
        P.append([T[P[-1][x]][x] for x in range(n)])
    return P


def inverse_from_table(T, e):
    n = len(T)
    inv = [None] * n
    for x in range(n):
        for y in range(n):
            if T[x][y] == e:
                inv[x] = y
                break
    return inv


def power_any(T, e, inv, x, t):
    """x^t for any integer t, by repeated multiplication (t < 0 via the inverse)."""
    if t < 0:
        x = inv[x]
        t = -t
    r = e
    for _ in range(t):
        r = T[r][x]
    return r
