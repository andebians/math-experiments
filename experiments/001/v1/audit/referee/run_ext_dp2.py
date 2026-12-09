"""Driver for ext_dp.c: exact test of Theorem 'ext' by counting DPs.
usage: python3 run_ext_dp.py LO HI [unsorted]"""
import os
import subprocess
import sys
import time

from common import formula, sorted_boxes, ordered_boxes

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
bad = 0
t0 = time.time()
for b in boxes:
    out = subprocess.run([os.path.join(here, "ext_dp2")] + [str(x) for x in b],
                         capture_output=True, text=True, check=True).stdout.split()
    N, k, cas, M, nopt, ncond, mn, mx = int(out[0]), int(out[1]), out[2], int(out[3]), int(out[4]), int(out[5]), int(out[6]), int(out[7])
    ok = (M == formula(b) and nopt == ncond and mn == M and mx == M)
    bad += (not ok)
    print("x".join(map(str, b)), "N=%d k=%d case(%s)" % (N, k, cas), "M=%d formula=%d" % (M, formula(b)),
          "#optimal=%d #conditions=%d" % (nopt, ncond), "lengths of condition-satisfying orderings: [%d,%d]" % (mn, mx),
          "OK" if ok else "FAIL", flush=True)
print("boxes: %d, failures: %d, time %.1fs" % (len(boxes), bad, time.time() - t0))
