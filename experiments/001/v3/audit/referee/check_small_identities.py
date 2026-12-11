"""Small identities used in the note: the two identities of Section 2, sum |2x-n-1| = floor(n^2/2),
the rules (eq:rules), (eq:pairs), d(t,nu_j(t)) = w(t)-|x_j(t)|, and the counts of boxes quoted in Section 8."""
import random
from itertools import product
from common import sorted_boxes, ordered_boxes

rng = random.Random(1)
# Section 2
for a in range(-12, 13):
    for b in range(-12, 13):
        if a * b <= 0:
            assert abs(a - b) == abs(a) + abs(b)
        else:
            assert abs(a - b) == abs(a) + abs(b) - 2 * min(abs(a), abs(b))
# Lemma cost: sum_{x=1}^n |2x-n-1| = floor(n^2/2)
for n in range(1, 2001):
    assert sum(abs(2 * x - n - 1) for x in range(1, n + 1)) == n * n // 2
wa = lambda u, v: all(x * y >= 0 for x, y in zip(u, v))
opp = lambda u, v: all(x * y <= 0 for x, y in zip(u, v))
neg = lambda u: tuple(-x for x in u)
for _ in range(200000):
    L = rng.randint(0, 5)
    u = tuple(rng.randint(-3, 3) for _ in range(L))
    v = tuple(rng.randint(-3, 3) for _ in range(L))
    z = (0,) * L
    assert opp(u, neg(v)) == wa(u, v)
    assert opp(u, neg(u)) and opp(z, v) and wa(z, v)
# (eq:pairs)
for _ in range(20000):
    L = rng.randint(1, 4)
    Z = [tuple(rng.randint(-2, 2) for _ in range(L))]
    for _ in range(rng.randint(0, 6)):
        # extend by a random weakly agreeing vector
        while True:
            c = tuple(rng.randint(-2, 2) for _ in range(L))
            if wa(Z[-1], c):
                Z.append(c)
                break
    pm = [t for z in Z for t in (z, neg(z))]
    mp = [t for z in Z for t in (neg(z), z)]
    assert all(opp(pm[i], pm[i + 1]) for i in range(len(pm) - 1))
    assert all(opp(mp[i], mp[i + 1]) for i in range(len(mp) - 1))
# d(t, nu_j(t)) = w(t) - |x_j(t)| in original units (doubled coordinates: L1 distance / 2)
for _ in range(20000):
    L = rng.randint(1, 6)
    t = tuple(rng.randint(-9, 9) for _ in range(L))
    j = rng.randrange(L)
    nu = tuple(c if i == j else -c for i, c in enumerate(t))
    assert sum(abs(a - b) for a, b in zip(t, nu)) == 2 * (sum(abs(c) for c in t) - abs(t[j]))
print("identities of Section 2, sum|2x-n-1| = floor(n^2/2) (n <= 2000), (eq:rules), (eq:pairs), d(t,nu_j t) = w(t)-|x_j(t)|: OK")

def prod(t):
    p = 1
    for x in t:
        p *= x
    return p
sb27 = sorted_boxes(27)
print("sorted boxes with N <= 27:", len(sb27), "dimensions:", sorted(set(len(b) for b in sb27)), "(note: 59 claimed, dims 1..4)")
print("sorted boxes with N <= 3000:", len(sorted_boxes(3000)), "(note: 30,168)")
print("ordered boxes with N <= 400:", len(ordered_boxes(400)), "(note: 10,232)")
print("ordered boxes with N <= 9:", len(ordered_boxes(9)), " sorted boxes with N <= 9:", len(sorted_boxes(9)), "(note: 'the 15 boxes with N <= 9')")
print("sorted boxes with N <= 20:", len(sorted_boxes(20)), " ordered:", len(ordered_boxes(20)), "(note: 'for 37 boxes with N <= 20')")
sb20 = sorted_boxes(20)
print("   of these: r=1: %d, r=2: %d, r=3: %d, r=4: %d; 2 x odd: %d; k=0: %d" % (
    sum(len(b) == 1 for b in sb20), sum(len(b) == 2 for b in sb20), sum(len(b) == 3 for b in sb20), sum(len(b) == 4 for b in sb20),
    sum(len(b) == 2 and b[0] == 2 and b[1] % 2 == 1 for b in sb20), sum(all(x % 2 for x in b) for b in sb20)))
print("3-dimensional sorted boxes with N <= 20:", [b for b in sb20 if len(b) == 3])
