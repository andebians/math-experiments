"""Task 2c driver: run the text-only construction on many boxes.

usage: python3 run_constr.py sorted LO HI [reps]     all sorted boxes with LO <= N <= HI
       python3 run_constr.py ordered LO HI [reps]    all boxes in every order of the sides
"""
import random
import sys
import time

from common import sorted_boxes, ordered_boxes
from constr import check_box, Construction

mode, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
reps_ = int(sys.argv[4]) if len(sys.argv) > 4 else 1
rng = random.Random(20261208 + lo + 7 * hi + (0 if mode == "sorted" else 1))


def prod(t):
    q = 1
    for x in t:
        q *= x
    return q


boxes = sorted_boxes(hi) if mode == "sorted" else ordered_boxes(hi)
total_upto_hi = len(boxes)
boxes = [b for b in boxes if prod(b) >= lo]
t0 = time.time()
bad = []
cases = {}
maxr = 0
for b in boxes:
    for _ in range(reps_):
        ok, msg = check_box(b, rng)
        if not ok:
            bad.append((b, msg))
    cs = Construction(b, rng).case()
    cases[cs] = cases.get(cs, 0) + 1
    maxr = max(maxr, len(b))
print("mode=%s  %d <= N <= %d: %d boxes (number of boxes with N <= %d: %d), repetitions per box: %d, max dimension %d"
      % (mode, lo, hi, len(boxes), hi, total_upto_hi, reps_, maxr))
print("cases:", cases)
print("failures:", len(bad), bad[:10])
print("time %.1fs" % (time.time() - t0))
