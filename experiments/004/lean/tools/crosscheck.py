#!/usr/bin/env python3
"""Compare the values of the Lean definitions (written by tools/CrossCheck.lean) with the Python
reference implementation code/family_a.py and code/explicit_bijections.py.

Usage (from the package directory):  python3 -B tools/crosscheck.py [path-to-code-directory]
"""
import os
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
code = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "..", "..", "code")
sys.path.insert(0, code)
from family_a import make_group, power_table          # noqa: E402
from explicit_bijections import beta, F               # noqa: E402


def tup(s):
    return tuple(int(a) for a in s.split())


groups = {}


def grp(m, var):
    if (m, var) not in groups:
        groups[(m, var)] = make_group(m, var)
    return groups[(m, var)]


def qmul(var, q, r):
    # multiplication of Q through the group with m = 1
    _, mul = grp(1, var)
    return mul((0, 0) + q, (0, 0) + r)[2:]


def power(m, var, x, t):
    _, mul = grp(m, var)
    y = (0, 0, 0, 0, 0, 0)
    for _ in range(t):
        y = mul(y, x)
    return y


counts = {}
bad = 0
path = os.path.join(here, "..", "logs", "crosscheck_lean_values.txt")
with open(path) as fh:
    for line in fh:
        parts = [p.strip() for p in line.rstrip("\n").split("|")]
        head = parts[0].split()
        kind = head[0]
        counts[kind] = counts.get(kind, 0) + 1
        if kind == "Q":
            ok = qmul(head[1], tup(parts[1]), tup(parts[2])) == tup(parts[3])
        elif kind == "I":
            q = tup(parts[1])
            inv = tup(parts[2])
            i, j1, j2, e = q
            signs = (i % 2, (i + e) % 2)
            ok = qmul(head[1], q, inv) == (0, 0, 0, 0) and qmul(head[1], inv, q) == (0, 0, 0, 0) \
                and tup(parts[3]) == signs
        elif kind == "M":
            var, m = head[1], int(head[2])
            _, mul = grp(m, var)
            ok = mul(tup(parts[1]), tup(parts[2])) == tup(parts[3])
        elif kind == "P":
            var, m, t = head[1], int(head[2]), int(head[3])
            ok = power(m, var, tup(parts[1]), t) == tup(parts[2])
        elif kind == "B":
            ok = beta(tup(parts[1])) == tup(parts[2])
        elif kind == "F":
            m, t = int(head[1]), int(head[2])
            ok = F(tup(parts[1]), t, m) == tup(parts[2])
        else:
            ok = False
        if not ok:
            bad += 1
            if bad <= 10:
                print("MISMATCH:", line.strip())

expected = {"Q": 2 * 32 * 32, "I": 2 * 32, "M": 2 * 288 * 288,
            "P": 2 * 12 * 288 + 2 * 20 * 800, "B": 32, "F": 12 * 288 + 20 * 800 + 36 * 2592}
print("lines per kind:", dict(sorted(counts.items())))
print("expected      :", dict(sorted(expected.items())))
complete = counts == expected
print("all expected lines present:", complete)
print("mismatches:", bad)
sys.exit(0 if (bad == 0 and complete) else 1)
