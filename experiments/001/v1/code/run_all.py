"""Compare the exact maximum (Held-Karp DP, ./heldkarp) with the closed formula (formula.py) for all
boxes with sorted sides >= 2 and MINN <= N <= MAXN.

Usage:  cc -O3 -o heldkarp heldkarp.c
        python3 run_all.py MAXN [MINN]      (N = 27 needs about 7.2 GB of memory)
"""
import subprocess, sys, itertools
from math import prod
from formula import predicted, S
maxN = int(sys.argv[1]); minN = int(sys.argv[2]) if len(sys.argv) > 2 else 2
boxes = []
def gen(prefix, start, p):
    if prefix and minN <= p <= maxN: boxes.append(tuple(prefix))
    n = start
    while p * n <= maxN:
        gen(prefix + [n], n, p * n); n += 1
gen([], 2, 1)
boxes.sort(key=lambda b: (prod(b), len(b), b))
bad = 0
for b in boxes:
    out = subprocess.run(['./heldkarp'] + [str(x) for x in b], capture_output=True, text=True).stdout.strip()
    M = int(out.split('M=')[1])
    p = predicted(b); k = sum(1 for n in b if n % 2 == 0)
    flag = 'OK' if M == p else 'MISMATCH'
    if M != p: bad += 1
    print(f"{'x'.join(map(str,b)):>10} N={prod(b):>2} k={k} S={S(b):>4} M={M:>4} pred={p:>4} cost={S(b)-M} {flag}", flush=True)
print('boxes', len(boxes), 'mismatches', bad)
