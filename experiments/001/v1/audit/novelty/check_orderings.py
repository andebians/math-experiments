import json, sys
# Independent arithmetic check of two published orderings (data only; nothing from the files is executed).
d = json.load(open(sys.argv[1], encoding='utf-8'))
o = [tuple(v) for v in d['witness']['ordering']]
assert len(o) == 27 and len(set(o)) == 27 and all(1 <= c <= 3 for v in o for c in v)
L = sum(sum(abs(a - b) for a, b in zip(u, v)) for u, v in zip(o, o[1:]))
print('armchair 3x3x3 ordering: bijective, Manhattan length =', L)
# LuminaBench ordering for 2x3x4, numbering 12x+4y+z (copied from its paper.tex)
seq = [5,15,8,19,1,23,4,22,0,18,9,14,21,7,12,10,13,11,16,3,20,2,17,6]
assert sorted(seq) == list(range(24))
pts = [(n // 12, (n % 12) // 4, n % 4) for n in seq]
L2 = sum(sum(abs(a - b) for a, b in zip(u, v)) for u, v in zip(pts, pts[1:]))
print('LuminaBench 2x3x4 ordering: bijective, Manhattan length =', L2)
# formula of the note
def M(sides):
    N = 1
    for s in sides: N *= s
    S = sum((N // s) * (s * s // 2) for s in sides)
    k = sum(1 for s in sides if s % 2 == 0)
    if k == 0: c = 1
    elif len(sides) == 2 and sorted(sides)[0] == 2 and sorted(sides)[1] % 2 == 1: c = 2
    else: c = k + 2 ** (k - 1) - 1
    return S - c
print('note formula: M(3,3,3) =', M([3,3,3]), ' M(2,3,4) =', M([2,3,4]))
# Jiang 2014 Theorem 3.1 versus the note's formula for 3 <= a,b <= 40
def jiang(a, b):
    if a % 2 == 0 and b % 2 == 0: return (a*a*b + b*b*a) // 2 - 3
    if a % 2 == 0 and b % 2 == 1: return (a*a*b + b*b*a - a) // 2 - 1
    if a % 2 == 1 and b % 2 == 0: return (a*a*b + b*b*a - b) // 2 - 1
    return (a*a*b + b*b*a - a - b) // 2 - 1
bad = [(a, b) for a in range(3, 41) for b in range(3, 41) if jiang(a, b) != M([a, b])]
print('Jiang Thm 3.1 vs note formula, 3<=a,b<=40: mismatches =', bad[:5], len(bad))
# hypercube: Okamoto-Zhang-Saenpholphat Prop. 2.3 / Kchikech et al. Lemma 2 versus the note's formula
bad2 = [n for n in range(2, 16) if 2 ** (n - 1) * (2 * n - 1) - n + 1 != M([2] * n)]
print('hypercube 2^(n-1)(2n-1)-n+1 vs note formula, 2<=n<=15: mismatches =', bad2)
print('path floor(n^2/2)-1 vs note formula, 2<=n<=60: mismatches =', [n for n in range(2, 61) if n * n // 2 - 1 != M([n])])
