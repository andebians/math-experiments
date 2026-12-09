# Independent arithmetic checks (own code; reads no third-party file).
from itertools import product
from fractions import Fraction

def S(sides):
    N = 1
    for n in sides: N *= n
    return sum((N // n) * (n * n // 2) for n in sides)

def c(sides):
    sides = [n for n in sides]
    k = sum(1 for n in sides if n % 2 == 0)
    r = len(sides)
    if k == 0: return 1
    if r == 2 and 2 in sides and any(n % 2 == 1 for n in sides): return 2
    return k + 2 ** (k - 1) - 1

def M(sides): return S(sides) - c(sides)
def U(sides):  # Yuan (6), general (allows mu=1)
    N = 1
    for n in sides: N *= n
    tot = 0
    for n in sides:
        mu = N // n
        tot += mu * (n * n // 2) - (1 if n % 2 == 0 else 0) - (1 if (mu == 1 and n % 2 == 1) else 0)
    return tot

# 1. OZS: P_n and Q_r
for n in range(2, 200):
    assert M([n]) == n * n // 2 - 1
for r in range(1, 25):
    assert M([2] * r) == r * 2 ** r - r - 2 ** (r - 1) + 1 == 2 ** (r - 1) * (2 * r - 1) - r + 1 == (2 ** (r - 1) - 1) * (2 * r - 1) + r
print("OZS Prop 4.3 (n=2..199) and Prop 2.3 / Dominus (r=1..24): agree with S-c")

# 2. Jiang Theorem 3.1 (a,b>2), a = x-size, b = y-size
def jiang(a, b):
    if a % 2 == 0 and b % 2 == 0: return Fraction(a * a * b + b * b * a, 2) - 3
    if a % 2 == 0 and b % 2 == 1: return Fraction(a * a * b + b * b * a - a, 2) - 1
    if a % 2 == 1 and b % 2 == 0: return jiang(b, a)
    return Fraction(a * a * b + b * b * a - a - b, 2) - 1
bad = [(a, b) for a in range(3, 121) for b in range(3, 121) if jiang(a, b) != M([a, b])]
print("Jiang Thm 3.1 vs S-c, 3<=a,b<=120: mismatches =", bad[:5], len(bad))
# what Jiang's formulas would give for a=2 or b=2 (outside his hypothesis)
print("Jiang formula extended to 2 x n (not claimed by Jiang):", [(n, int(jiang(2, n)), M([2, n])) for n in range(2, 9)])
# Lemma 3.2: sum of coordinatewise maxima = S - k
def jiang_lemma(a, b): return Fraction(a * a * b, 2) - 1 if a % 2 == 0 else Fraction((a * a - 1) * b, 2)
assert all(jiang_lemma(a, b) + jiang_lemma(b, a) == U([a, b]) == S([a, b]) - sum(1 for n in (a, b) if n % 2 == 0) for a in range(2, 80) for b in range(2, 80))
print("Jiang Lemma 3.2 sum = Yuan U_2 = S-k for 2<=a,b<80")

# 3. Yuan Theorem 1.1
def yuan(m, n):
    if min(m, n) == 2:
        nn = max(m, n); return Fraction((nn + 1) ** 2 - 4)
    if m % 2 == 0 and n % 2 == 0: return Fraction(m * n * (m + n), 2) - 3
    if m % 2 == 1 and n % 2 == 1: return Fraction(m * n * (m + n), 2) - Fraction(m + n, 2) - 1
    if m % 2 == 0: m, n = n, m
    return Fraction(m * n * (m + n), 2) - Fraction(n, 2) - 1
bad = [(a, b) for a in range(2, 121) for b in range(2, 121) if yuan(a, b) != M([a, b])]
print("Yuan Thm 1.1 vs S-c, 2<=m,n<=120: mismatches =", len(bad))
# Yuan table (D, M, U, kappa)
tab = {(2,2,2):(18,21,3),(2,2,3):(37,38,1),(2,2,4):(58,61,3),(2,2,5):(85,86,1),(2,3,3):(65,65,0),(3,3,2):(65,65,0)}
for D,(m,u,kap) in tab.items():
    k = sum(1 for n in D if n % 2 == 0)
    assert M(list(D)) == m and U(list(D)) == u == S(list(D)) - k and u - m == kap == 2 ** (k - 1) - 1, D
print("Yuan's six 3D values agree with S-c, U=S-k, kappa=2^(k-1)-1")
# U_r = S-k for all sides>=2, r>=2 ; r=1: U=S-1
for r in (2, 3, 4):
    for D in product(range(2, 8), repeat=r):
        assert U(list(D)) == S(list(D)) - sum(1 for n in D if n % 2 == 0)
assert all(U([n]) == S([n]) - 1 for n in range(2, 50))
print("U_r = S-k (r=2,3,4, sides 2..7); U_1 = S-1")
# Corollary 2: kappa = c-k ; r>=3: kappa=0 iff k=1
for r in (3, 4, 5):
    for D in product(range(2, 7), repeat=r):
        k = sum(1 for n in D if n % 2 == 0)
        kap = U(list(D)) - M(list(D))
        assert kap == c(list(D)) - k
        assert (kap == 0) == (k == 1)
        assert kap == (1 if k == 0 else 2 ** (k - 1) - 1)
print("Corollary 2 arithmetic OK for r=3,4,5 sides 2..6")
print("examples:", M([2,3,4]), S([2,3,4]), M([3,3,3]), S([3,3,3]), M([4,4,4]), S([4,4,4]))

# 4. LuminaBench ordering (numbers copied by me from paper.tex / Proof.lean text)
order = [5,15,8,19,1,23,4,22,0,18,9,14,21,7,12,10,13,11,16,3,20,2,17,6]
lean_path = [(0,1,1),(1,0,3),(0,2,0),(1,1,3),(0,0,1),(1,2,3),(0,1,0),(1,2,2),(0,0,0),(1,1,2),(0,2,1),(1,0,2),(1,2,1),(0,1,3),(1,0,0),(0,2,2),(1,0,1),(0,2,3),(1,1,0),(0,0,3),(1,2,0),(0,0,2),(1,1,1),(0,1,2)]
pts = [(t // 12, (t % 12) // 4, t % 4) for t in order]
assert sorted(order) == list(range(24)) and pts == lean_path and len(set(lean_path)) == 24
L = sum(sum(abs(x - y) for x, y in zip(u, v)) for u, v in zip(pts, pts[1:]))
print("LuminaBench ordering: permutation of 24 points, tex list == Lean path, length =", L, "; S=", S([2,3,4]), "U=", U([2,3,4]), "S-c=", M([2,3,4]))
# its class changes (xor of x-side and z-side)
side = [(p[0] == 0) ^ (p[2] < 2) for p in pts]
print("  class changes along ordering:", sum(1 for a, b in zip(side, side[1:]) if a != b), "; endpoints", pts[0], pts[-1])
