"""Task 2c, larger and unsorted boxes: special families and random boxes (random order of sides)."""
import random
import sys
import time

from constr import check_box, Construction

rng = random.Random(987654321)
t0 = time.time()
special = [
    (2,) * 17, (2,) * 16 + (3,), (3,) * 10, (3,) * 9 + (2,), (2, 3) * 6, (3, 2) * 6, (4,) * 8, (5,) * 7, (6,) * 6,
    (2, 100001), (100001, 2), (2, 3, 16667), (16667, 3, 2), (2, 2, 25001), (4, 25001), (25001, 4), (200000,), (199999,),
    (2, 99999, 1 + 0) if False else (2, 3, 3, 3, 3, 3, 3, 3, 3, 3), (3, 3, 3, 2, 3, 3, 3, 3, 3, 3), (2, 3, 5, 7, 9, 11, 13),
    (13, 11, 9, 7, 5, 3, 2), (2, 4, 6, 8, 10, 12), (12, 10, 8, 6, 4, 2), (3, 5, 7, 9, 11, 13), (7, 2, 7, 2, 7, 2, 7),
    (2, 2, 3, 3, 4, 4, 5, 5), (5, 4, 3, 2, 5, 4, 3, 2), (101, 103, 2), (2, 101, 103), (101, 2, 103), (100, 101, 3), (99, 100, 2, 3),
    (2, 3), (3, 2), (2, 5), (5, 2), (2, 3, 3), (3, 2, 3), (3, 3, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2), (2, 4, 3), (3, 4, 2), (4, 3, 2),
    (2, 3, 4), (4, 2, 3), (3, 2, 4), (2, 99), (99, 2), (2, 3, 99), (99, 3, 2), (2, 2, 2, 99), (2, 99, 2, 2), (6, 99), (99, 6),
]
bad = []
maxN = 0
for b in special:
    N = 1
    for x in b:
        N *= x
    maxN = max(maxN, N)
    for _ in range(2):
        ok, msg = check_box(b, rng)
        if not ok:
            bad.append((b, msg))
print("special boxes: %d (largest N = %d), failures: %d %s  [%.1fs]" % (len(special), maxN, len(bad), bad[:5], time.time() - t0))

# random boxes, random order of sides
nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 400
cap = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
cnt = 0
cases = {}
t0 = time.time()
while cnt < nrand:
    r = rng.randint(1, 12)
    sides = []
    N = 1
    for _ in range(r):
        hi = max(2, min(40, cap // N))
        if cap // N < 2:
            break
        # bias towards small sides, and sometimes large ones
        n = rng.choice([2, 2, 2, 3, 3, 3, 4, 5, 6, 7, rng.randint(2, hi)])
        if N * n > cap:
            continue
        sides.append(n)
        N *= n
    if not sides:
        continue
    rng.shuffle(sides)
    b = tuple(sides)
    ok, msg = check_box(b, rng)
    if not ok:
        bad.append((b, msg))
    cs = Construction(b, rng).case()
    cases[cs] = cases.get(cs, 0) + 1
    cnt += 1
print("random boxes (random order of sides, N <= %d): %d, cases %s, failures: %d %s  [%.1fs]"
      % (cap, cnt, cases, len(bad), bad[:5], time.time() - t0))
