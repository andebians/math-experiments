#!/usr/bin/env python3
"""Audit: plain enumeration of all orderings of very small boxes (validates check_tables.held_karp_max
and counts the optimal orderings)."""
from itertools import permutations, product
from math import prod
from check_tables import note_S, note_c, note_d, held_karp_max

for sides in [(2,), (3,), (4,), (5,), (6,), (7,), (8,), (2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (2, 2, 2), (3, 3)]:
    V = list(product(*[range(n) for n in sides]))
    best, cnt = -1, 0
    for perm in permutations(V):
        L = sum(note_d(perm[t], perm[t + 1]) for t in range(len(V) - 1))
        if L > best:
            best, cnt = L, 1
        elif L == best:
            cnt += 1
    hk = held_karp_max(sides)
    print(f"{'x'.join(map(str, sides)):6s} N={prod(sides)} max over all {len(V)}! orderings = {best} "
          f"(attained by {cnt} orderings); Held-Karp = {hk}; S - c = {note_S(sides) - note_c(sides)}  "
          f"{'OK' if best == hk == note_S(sides) - note_c(sides) else 'MISMATCH'}", flush=True)
