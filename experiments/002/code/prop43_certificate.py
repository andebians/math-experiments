#!/usr/bin/env python3
"""
prop43_certificate.py -- write or check the certificate of Proposition 4.3 of the note.

Notation of the note: L_ij (i, j = 1, 2, 3) are the nine linear forms of the matrix (2.1).  A
partition pi of the nine forms into three triples has the half-surface polynomial

    F_pi = sum over the three triples T of the product of the six forms not in T.

Let rho be the partition into the rows.  For each of the 278 partitions pi other than the rows and
the columns, the certificate file lists seven positive integers c_0, ..., c_6 with

    59000^6 * (F_pi - F_rho) = sum_{m=0}^{6} c_m * A^m * B^(6-m),          (*)
    A = 100u + 494s,   B = 96s - 100u.

On the cone -494s <= 100u <= 96s, s >= 1, one has A >= 0, B >= 0 and A + B = 590s > 0, so the right
hand side is positive there.  This is equation (4.2) of the note.

    python3 prop43_certificate.py check [FILE]     verify a certificate file
    python3 prop43_certificate.py write [FILE]     recompute the coefficients and write the file

FILE defaults to ../certificates/prop43_coefficients.txt (relative to this script).

"check" verifies, for every line of the file, the identity (*) as an identity between polynomials
in s and u with integer coefficients: the left side is expanded from the nine forms, the right side
from the listed integers.  It also verifies that the lines are exactly the 278 partitions, each
once, and that all listed integers are positive.  "write" obtains the coefficients by substituting
59000 s = 100 (A + B), 59000 u = 96 A - 494 B into F_pi - F_rho; this is not the route taken by
verify.py (which multiplies out the forms P_ij A + Q_ij B) nor the one taken in the Lean proof.

Python 3 standard library only; exact integer arithmetic.  Written by the same AI system as the
note.
"""
import os
import sys
from itertools import combinations

# L_ij = m*s + b*u, keyed by the two digits "ij"
FORMS = {"11": (1367, 59), "12": (277, 1), "13": (87, -1),
         "21": (107, -1), "22": (1877, 65), "23": (193, 1),
         "31": (238, 1), "32": (61, -1), "33": (2273, 71)}
KEYS = sorted(FORMS)
ROWS = (("11", "12", "13"), ("21", "22", "23"), ("31", "32", "33"))
COLS = (("11", "21", "31"), ("12", "22", "32"), ("13", "23", "33"))


# A binary form sum_k a[k] * x^(d-k) * y^k of degree d is the list a of length d + 1.
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def add(p, q):
    assert len(p) == len(q)
    return [a + b for a, b in zip(p, q)]


def sub(p, q):
    assert len(p) == len(q)
    return [a - b for a, b in zip(p, q)]


def power(p, n):
    r = [1]
    for _ in range(n):
        r = mul(r, p)
    return r


def half_surface(partition):
    """F_pi as a binary sextic in (s, u)."""
    total = [0] * 7
    for triple in partition:
        prod = [1]
        for k in KEYS:
            if k not in triple:
                prod = mul(prod, list(FORMS[k]))
        total = add(total, prod)
    return total


def all_partitions():
    """The 280 partitions of the nine keys into three triples, in a fixed order."""
    out = []
    first = KEYS[0]
    rest = KEYS[1:]
    for c1 in combinations(rest, 2):
        t1 = (first,) + c1
        left = [k for k in rest if k not in c1]
        second = left[0]
        for c2 in combinations(left[1:], 2):
            t2 = (second,) + c2
            t3 = tuple(k for k in left[1:] if k not in c2)
            out.append((t1, t2, t3))
    return out


def canonical(partition):
    return tuple(sorted(tuple(sorted(t)) for t in partition))


def expand_in_AB(g):
    """Coefficients c_0..c_6 with 59000^6 * g(s,u) = sum_m c[m] * A^m * B^(6-m)."""
    # 59000 s = 100 A + 100 B and 59000 u = 96 A - 494 B; forms in (A, B) are lists [coeff of
    # A^d, ..., coeff of B^d]
    s_ab = [100, 100]
    u_ab = [96, -494]
    total = [0] * 7
    for k, coeff in enumerate(g):                     # term coeff * s^(6-k) * u^k
        term = mul(power(s_ab, 6 - k), power(u_ab, k))
        total = add(total, [coeff * t for t in term])
    # total[j] is the coefficient of A^(6-j) B^j, so c_m = total[6-m]
    return [total[6 - m] for m in range(7)]


def expand_in_su(c):
    """sum_m c[m] * A^m * B^(6-m) as a binary sextic in (s, u), A = 494s + 100u, B = 96s - 100u."""
    a_su = [494, 100]
    b_su = [96, -100]
    total = [0] * 7
    for m, coeff in enumerate(c):
        term = mul(power(a_su, m), power(b_su, 6 - m))
        total = add(total, [coeff * t for t in term])
    return total


def fmt(partition):
    return "|".join(",".join(t) for t in partition)


def write(path):
    f_rho = half_surface(ROWS)
    assert f_rho == half_surface(COLS), "rows and columns do not tie"
    special = {canonical(ROWS), canonical(COLS)}
    lines = ["# Certificate of Proposition 4.3: for each partition pi of the nine forms L_ij into",
             "# three triples, other than the rows and the columns, positive integers c_0 ... c_6 with",
             "#   59000^6 * (F_pi - F_rho) = sum_m c_m * A^m * B^(6-m),  A = 100u + 494s,  B = 96s - 100u.",
             "# Line format: the three triples of index pairs ij, then c_0 c_1 ... c_6.",
             "# Check with: python3 code/prop43_certificate.py check"]
    n = 0
    for p in all_partitions():
        if canonical(p) in special:
            continue
        c = expand_in_AB(sub(half_surface(p), f_rho))
        lines.append("%s : %s" % (fmt(p), " ".join(str(x) for x in c)))
        n += 1
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    print("wrote %d lines to %s" % (n, path))


def check(path):
    f_rho = half_surface(ROWS)
    ok = True
    if f_rho != half_surface(COLS):
        print("FAIL  F_rows != F_columns")
        ok = False
    expected = {canonical(p) for p in all_partitions()}
    if len(expected) != 280:
        print("FAIL  enumeration of the partitions")
        ok = False
    expected -= {canonical(ROWS), canonical(COLS)}
    listed = set()      # partitions that occur in the file
    valid = set()       # partitions for which all checks succeeded
    smallest = largest = None
    with open(path, encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            left, right = line.split(":")
            partition = tuple(tuple(t.split(",")) for t in left.strip().split("|"))
            c = [int(x) for x in right.split()]
            key = canonical(partition)
            flat = sorted(k for t in partition for k in t)
            if len(partition) != 3 or any(len(t) != 3 for t in partition) or flat != KEYS:
                print("FAIL  line %d: not a partition of the nine forms into three triples" % lineno)
                ok = False
                continue
            if key not in expected or key in listed:
                print("FAIL  line %d: partition repeated, or it is the rows or the columns" % lineno)
                ok = False
                continue
            listed.add(key)
            if len(c) != 7 or min(c) <= 0:
                print("FAIL  line %d: not seven positive integers" % lineno)
                ok = False
                continue
            lhs = [59000 ** 6 * x for x in sub(half_surface(partition), f_rho)]
            if lhs != expand_in_su(c):
                print("FAIL  line %d: identity (*) does not hold" % lineno)
                ok = False
                continue
            valid.add(key)
            smallest = min(c) if smallest is None else min(smallest, min(c))
            largest = max(c) if largest is None else max(largest, max(c))
    if listed != expected:
        print("FAIL  %d of the 278 partitions are missing" % len(expected - listed))
        ok = False
    ok = ok and valid == expected
    print("partitions verified: %d of 278" % len(valid))
    if smallest is not None:
        print("coefficients verified: %d, all positive; smallest %.3e, largest %.3e"
              % (7 * len(valid), smallest, largest))
    print("certificate %s" % ("VALID" if ok else "INVALID"))
    return ok


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    default = os.path.join(here, "..", "certificates", "prop43_coefficients.txt")
    if len(argv) < 2 or argv[1] not in ("check", "write"):
        raise SystemExit(__doc__)
    path = argv[2] if len(argv) > 2 else default
    if argv[1] == "write":
        write(path)
        return 0
    return 0 if check(path) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
