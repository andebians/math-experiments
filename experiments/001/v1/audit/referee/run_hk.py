"""Task 2a: exact maximum by Held-Karp (own C code hk.c) vs. the formula of Theorem 1.

usage: python3 run_hk.py LO HI [unsorted]
  runs all sorted boxes with LO <= N <= HI (sides >= 2, all dimensions);
  with a third argument also runs all *unsorted* (every order) boxes in that range.
"""
import subprocess
import sys
import time
import os

from common import formula, S_of, c_of, sorted_boxes, ordered_boxes

here = os.path.dirname(os.path.abspath(__file__))
lo, hi = int(sys.argv[1]), int(sys.argv[2])
allorders = len(sys.argv) > 3

boxes = ordered_boxes(hi) if allorders else sorted_boxes(hi)


def prod(t):
    p = 1
    for x in t:
        p *= x
    return p


boxes = [b for b in boxes if lo <= prod(b) <= hi]
boxes.sort(key=lambda b: (prod(b), len(b), b))
t0 = time.time()
bad = 0
for b in boxes:
    out = subprocess.run([os.path.join(here, "hk")] + [str(x) for x in b],
                         capture_output=True, text=True, check=True).stdout.split()
    N, best = int(out[0]), int(out[1])
    f = formula(b)
    ok = (best == f)
    bad += (not ok)
    print("x".join(map(str, b)), "N=%d" % N, "DP=%d" % best, "S=%d c=%d formula=%d" % (S_of(b), c_of(b), f),
          "OK" if ok else "MISMATCH", flush=True)
print("boxes: %d, mismatches: %d, time %.1fs" % (len(boxes), bad, time.time() - t0))
