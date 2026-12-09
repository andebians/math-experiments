#!/usr/bin/env python3
"""Independent check of the theorem on Z-groups (all Sylow subgroups cyclic):
   two Z-groups with the same multiset of element orders admit a bijection F with F(x^t) = F(x)^t for all t.

Every Z-group is metacyclic, G = <x, y | x^a = y^b = 1, y x y^-1 = x^r>, gcd(a, b) = 1, r^b = 1 mod a
(Hoelder, Burnside, Zassenhaus).  For every n <= NMAX we build all such presentations with a*b = n, group them by
order multiset computed by brute force, and for every class we construct the bijection of the proof between the
first member and every other member and verify F(x^t) = F(x)^t for all x and all t = 0, ..., ord(x)-1 by brute force.
usage: zgroups_check.py NMAX
"""
import sys, math
from collections import Counter, defaultdict

def build(a, b, r):
    rp = [pow(r, j, a) for j in range(b)]
    def mul(x, y):
        return ((x[0] + rp[x[1]] * y[0]) % a, (x[1] + y[1]) % b)
    elems = [(i, j) for j in range(b) for i in range(a)]
    return elems, mul

def powers(x, mul, e):
    """list [x^0, x^1, ...] until the identity recurs; returns (order, list)"""
    lst = [e]
    cur = x
    while cur != e:
        lst.append(cur)
        cur = mul(cur, x)
    return len(lst), lst

def analyse(a, b, r):
    elems, mul = build(a, b, r)
    e = (0, 0)
    pw = {x: powers(x, mul, e) for x in elems}
    n = a * b
    orders = Counter(o for o, _ in pw.values())
    # primes with a normal Sylow subgroup: number of elements of p-power order equals n_p
    amax = 1
    for p in set(pf(n)):
        npart = 1
        while n % (npart * p) == 0: npart *= p
        if sum(c for o, c in orders.items() if npart % o == 0) == npart:
            amax *= npart
    bmax = n // amax
    A = [x for x in elems if amax % pw[x][0] == 0]          # the normal cyclic Hall subgroup of order amax
    assert len(A) == amax
    gA = next(x for x in A if pw[x][0] == amax)             # A is cyclic
    gB = next(x for x in elems if pw[x][0] == bmax and pw[x][1][1] == x and x[0] == 0) if False else None
    # complement: a cyclic Hall subgroup of order bmax inside <y>; y = (0,1) has order b, and bmax | b need not
    # hold when Sylow subgroups of <x> are ... (they are normal, so all primes of a divide amax): bmax | b.
    assert b % bmax == 0
    y = (0, 1)
    gB = pw[y][1][(b // bmax) % b] if bmax > 1 else e
    assert pw[gB][0] == bmax
    return dict(elems=elems, mul=mul, pw=pw, orders=orders, amax=amax, bmax=bmax, gA=gA, gB=gB, e=e)

def pf(n):
    out = []; d = 2
    while d * d <= n:
        while n % d == 0: out.append(d); n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def inv(x, G):
    o, lst = G['pw'][x]
    return lst[(o - 1) % o] if o > 1 else x

def bijection(G, H):
    """F((u h u^-1) c) = (alpha(u) beta(h) alpha(u)^-1) alpha(c), alpha: A -> A', beta: B -> B' isomorphisms of
    cyclic groups, h in B, u in A, c in C_A(h)."""
    amax, bmax = G['amax'], G['bmax']
    if (amax, bmax) != (H['amax'], H['bmax']): return None
    AG = G['pw'][G['gA']][1]; AH = H['pw'][H['gA']][1]     # A = {gA^i}
    BG = G['pw'][G['gB']][1]; BH = H['pw'][H['gB']][1]
    mulG, mulH = G['mul'], H['mul']
    F = {}
    for j in range(bmax):
        h, h2 = BG[j], BH[j]
        cent = [i for i in range(amax) if mulG(AG[i], h) == mulG(h, AG[i])]
        cent2 = [i for i in range(amax) if mulH(AH[i], h2) == mulH(h2, AH[i])]
        if cent != cent2: return None                      # |C_A(h)| differs: order multisets would differ
        for i in range(amax):
            u, u2 = AG[i], AH[i]
            conj = mulG(mulG(u, h), inv(u, G)); conj2 = mulH(mulH(u2, h2), inv(u2, H))
            for k in cent:
                x = mulG(conj, AG[k]); x2 = mulH(conj2, AH[k])
                if F.setdefault(x, x2) != x2: return None  # not well defined
    if len(F) != len(G['elems']) or len(set(F.values())) != len(F): return None
    return F

def verify(G, H, F):
    for x in G['elems']:
        o, lst = G['pw'][x]
        o2, lst2 = H['pw'][F[x]]
        if o != o2: return False
        for t in range(o):
            if F[lst[t]] != lst2[t]: return False
    return True

NMAX = int(sys.argv[1])
tot_groups = tot_classes = tot_multi = tot_pairs = 0
for n in range(1, NMAX + 1):
    pres = []
    for a in range(1, n + 1):
        if n % a: continue
        b = n // a
        if math.gcd(a, b) != 1: continue
        for r in range(1, a + 1):
            if math.gcd(r, a) == 1 and pow(r, b, a) == 1 % a:
                pres.append((a, b, r))
    classes = defaultdict(list)
    for (a, b, r) in pres:
        G = analyse(a, b, r)
        classes[tuple(sorted(G['orders'].items()))].append(((a, b, r), G))
    tot_groups += len(pres); tot_classes += len(classes)
    for key, lst in classes.items():
        if len(lst) > 1: tot_multi += 1
        (p0, G0) = lst[0]
        for (p1, G1) in lst[1:]:
            F = bijection(G0, G1)
            if F is None or not verify(G0, G1, F):
                print("FAILURE", n, p0, p1); sys.exit(1)
            tot_pairs += 1
print(f"n <= {NMAX}: {tot_groups} metacyclic presentations with coprime a, b; {tot_classes} order-multiset classes "
      f"({tot_multi} with more than one presentation); {tot_pairs} bijections constructed and verified; no failure")
