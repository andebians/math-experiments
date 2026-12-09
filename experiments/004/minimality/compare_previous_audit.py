#!/usr/bin/env python3
"""compare_previous_audit.py <audit_min.log> <audit_192_pairs.g>

Consistency check against the earlier audit (not part of the certificate).

The earlier audit listed (audit_min.log) the 1250 pairs of non-nilpotent groups
of equal order < 288 with equal order multisets that a weak Gamma_t invariant
(in-degree statistics) does not separate, and (audit_192_pairs.g) the 47 of
them, all of order 192, whose weighted posets of cyclic subgroups nauty found
non-isomorphic.  The remaining 1203 pairs were declared ~2 by a theorem of the
source paper.  Here the same 1203 pairs must be exactly the pairs of groups
lying in a common ~2-class of the certificate (joined by verified bijections),
and the 47 pairs must lie in different ~2-classes.
"""
import os
import re
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))


def cert_pairs():
    same, diff = set(), set()
    for fn in sorted(os.listdir(os.path.join(HERE, "cert"))):
        if not re.fullmatch(r"o\d+\.txt", fn):
            continue
        n = int(fn[1:-4])
        classes = []
        with open(os.path.join(HERE, "cert", fn)) as fh:
            for line in fh:
                t = line.split()
                if not t:
                    continue
                if t[0] == "CLASS":
                    classes.append([])
                elif t[0] == "REP":
                    classes[-1].append([int(t[1])])
                elif t[0] == "BIJ":
                    classes[-1][-1].append(int(t[1]))
        for c in classes:
            for p in c:
                for a, b in combinations(sorted(p), 2):
                    same.add((n, a, b))
            for p, q in combinations(c, 2):
                for a in p:
                    for b in q:
                        diff.add((n, min(a, b), max(a, b)))
    return same, diff


def main():
    audit_log, pairs192 = sys.argv[1], sys.argv[2]
    txt = open(audit_log).read()
    claimed = int(re.search(r"not separated by in-degree invariant:\s*(\d+)", txt).group(1))
    audit = {(int(a), min(int(b), int(c)), max(int(b), int(c)))
             for a, b, c in re.findall(r"\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]", txt)}
    p192 = {(192, min(int(a), int(b)), max(int(a), int(b)))
            for a, b in re.findall(r"\[\s*(\d+),\s*(\d+)\s*\]", open(pairs192).read())}
    same, diff = cert_pairs()
    print("previous audit (%s): %d pairs announced, %d pairs parsed" % (os.path.basename(audit_log), claimed, len(audit)))
    print("previous audit (%s): %d pairs of order 192 with non-isomorphic posets" % (os.path.basename(pairs192), len(p192)))
    print("certificate: %d pairs inside a common ~2-class, %d pairs in different ~2-classes of one order-multiset class"
          % (len(same), len(diff)))
    lam_iso = audit - p192
    ok = True
    for label, cond in [
        ("the 47 pairs are among the 1250", p192 <= audit),
        ("1250 - 47 = 1203 pairs remain", len(lam_iso) == 1203 and claimed == 1250 == len(audit)),
        ("the 1203 remaining pairs are exactly the pairs inside a common ~2-class of the certificate", lam_iso == same),
        ("the 47 pairs lie in different ~2-classes of the certificate", p192 <= diff),
        ("every other pair in different ~2-classes was already separated by the in-degree invariant",
         (diff - p192).isdisjoint(audit)),
    ]:
        print("  %-95s %s" % (label + ":", "yes" if cond else "NO"))
        ok = ok and cond
    print("NO DISCREPANCY WITH THE PREVIOUS AUDIT" if ok else "DISCREPANCY WITH THE PREVIOUS AUDIT")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
