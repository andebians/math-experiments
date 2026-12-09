#!/usr/bin/env python3
"""test_verifier.py -- negative tests for verify_minimality.g.

The verifier is run, unchanged, on damaged copies of the certificate.  Every
damaged copy must be rejected ("FINAL RESULT: FAIL") with the expected message;
the undamaged copy must pass.  This shows that the checks of the verifier are
not vacuous.  Nothing in cert/ or control/ is modified: the copies live in
work/mutation/ and are removed afterwards.

Usage:  GAP=/path/to/gap python3 test_verifier.py     (default: "gap" on PATH)
Runs two GAP processes at a time.
"""
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
GAP = os.environ.get("GAP", "gap")
TMP = os.path.join(HERE, "work", "mutation")


def rd(d, rel):
    with open(os.path.join(d, rel)) as fh:
        return fh.read().split("\n")


def wr(d, rel, lines):
    with open(os.path.join(d, rel), "w") as fh:
        fh.write("\n".join(lines))


def first(lines, prefix, start=0):
    return next(k for k in range(start, len(lines)) if lines[k].startswith(prefix))


def set_field(line, key, delta):
    t = line.split()
    k = t.index(key) + 1
    t[k] = str(int(t[k]) + delta)
    return " ".join(t)


# --- mutations ---------------------------------------------------------------
def m_none(d):
    pass


def m_swap_images(d):
    L = rd(d, "cert/o192.txt")
    k = first(L, "BIJ ")
    t = L[k].split()
    t[4], t[5] = t[5], t[4]          # images of the first two elements exchanged
    L[k] = " ".join(t)
    wr(d, "cert/o192.txt", L)


def m_not_injective(d):
    L = rd(d, "cert/o160.txt")
    k = first(L, "BIJ ")
    t = L[k].split()
    t[6] = t[7]
    L[k] = " ".join(t)
    wr(d, "cert/o160.txt", L)


def m_missing_file(d):
    os.remove(os.path.join(d, "cert/o72.txt"))


def m_dropped_class(d):
    L = rd(d, "cert/o96.txt")
    k = max(i for i, s in enumerate(L) if s.startswith("CLASS "))
    e = first(L, "END ")
    ng = int(L[k].split()[3])
    h = first(L, "ORDER ")
    L[h] = set_field(set_field(L[h], "CLASSES", -1), "GROUPS", -ng)
    wr(d, "cert/o96.txt", L[:k] + L[e:])


def m_dropped_group(d):
    L = rd(d, "cert/o144.txt")
    k = first(L, "BIJ ")
    c = max(i for i in range(k) if L[i].startswith("CLASS "))
    h = first(L, "ORDER ")
    L[c] = set_field(L[c], "GROUPS", -1)
    L[h] = set_field(L[h], "GROUPS", -1)
    del L[k]
    wr(d, "cert/o144.txt", L)


def m_split_class(d):
    # a bijection is withheld: SmallGroup(48,5) becomes a representative of its own
    L = rd(d, "cert/o48.txt")
    k = first(L, "BIJ 5 4 ")
    c = max(i for i in range(k) if L[i].startswith("CLASS "))
    L[c] = set_field(L[c], "P2CLASSES", +1)
    L[k] = "REP 5"
    wr(d, "cert/o48.txt", L)


def m_false_merge(d):
    # the two groups of order 72 are not ~2; claim that the identity list is a bijection
    L = rd(d, "cert/o72.txt")
    c = first(L, "CLASS ")
    r1 = first(L, "REP ")
    r2 = first(L, "REP ", r1 + 1)
    a, b = L[r1].split()[1], L[r2].split()[1]
    L[c] = set_field(L[c], "P2CLASSES", -1)
    L[r2] = "BIJ %s %s : %s" % (b, a, " ".join(str(v) for v in range(1, 73)))
    wr(d, "cert/o72.txt", L)


def m_bogus_file(d):
    wr(d, "cert/o6.txt", ["ORDER 6 CLASSES 1 GROUPS 2", "CLASS 1 GROUPS 2 P2CLASSES 2",
                          "REP 1", "REP 2", "END 6", ""])


def m_index(d):
    L = rd(d, "cert/INDEX.txt")
    k = first(L, "192 ")
    t = L[k].split()
    t[3] = str(int(t[3]) - 1)
    L[k] = " ".join(t)
    wr(d, "cert/INDEX.txt", L)


def m_wrong_target(d):
    L = rd(d, "cert/o48.txt")
    k = first(L, "BIJ 5 4 ")
    L[k] = L[k].replace("BIJ 5 4 ", "BIJ 5 9 ", 1)
    wr(d, "cert/o48.txt", L)


def m_garbage(d):
    L = rd(d, "cert/o224.txt")
    k = first(L, "BIJ ")
    t = L[k].split()
    t[10] = "x" + t[10]
    L[k] = " ".join(t)
    wr(d, "cert/o224.txt", L)


def m_duplicate(d):
    # SmallGroup(72, .) of the class is listed a second time
    L = rd(d, "cert/o72.txt")
    c = first(L, "CLASS ")
    h = first(L, "ORDER ")
    r1 = first(L, "REP ")
    L[c] = set_field(set_field(L[c], "GROUPS", +1), "P2CLASSES", +1)
    L[h] = set_field(L[h], "GROUPS", +1)
    L.insert(r1 + 1, L[r1])
    wr(d, "cert/o72.txt", L)


def m_moved_group(d):
    # a representative is moved from the first class of order 216 into the second one
    L = rd(d, "cert/o216.txt")
    c1 = first(L, "CLASS 1 ")
    c2 = first(L, "CLASS 2 ")
    reps = [i for i in range(c1, c2) if L[i].startswith("REP ")]
    k = next(i for i in reps if i + 1 == c2 or not L[i + 1].startswith("BIJ "))
    line = L[k]
    L[c1] = set_field(set_field(L[c1], "GROUPS", -1), "P2CLASSES", -1)
    L[c2] = set_field(set_field(L[c2], "GROUPS", +1), "P2CLASSES", +1)
    L.insert(c2 + 1, line)
    del L[k]
    wr(d, "cert/o216.txt", L)


def m_control_false_bijection(d):
    L = rd(d, "control/o288_class610.txt")
    c = first(L, "CLASS ")
    L[c] = set_field(L[c], "P2CLASSES", -1)
    k = first(L, "REP 621")
    del L[k]
    r = first(L, "REP 610")
    L.insert(r + 1, "BIJ 621 610 : " + " ".join(str(v) for v in range(1, 289)))
    wr(d, "control/o288_class610.txt", L)


def m_control_missing(d):
    os.remove(os.path.join(d, "control/o288_class610.txt"))


TESTS = [
    ("unchanged certificate", m_none, "PASS", "PART 1 RESULT: PASS"),
    ("two images of a bijection exchanged (order 192)", m_swap_images, "FAIL", "BIJECTION ERROR: order 192"),
    ("a value repeated in a bijection (order 160)", m_not_injective, "FAIL", "BIJECTION ERROR: order 160"),
    ("file cert/o72.txt deleted", m_missing_file, "FAIL", "COMPLETENESS ERROR: order 72"),
    ("last class of order 96 dropped", m_dropped_class, "FAIL", "COMPLETENESS ERROR: order 96"),
    ("one group of order 144 dropped", m_dropped_group, "FAIL", "COMPLETENESS ERROR: order 144"),
    ("bijection withheld: (48,5) made its own ~2-class", m_split_class, "FAIL",
     "NOT SEPARATED: SmallGroup(48,4) and SmallGroup(48,5)"),
    ("false bijection between the two groups of order 72", m_false_merge, "FAIL", "BIJECTION ERROR: order 72"),
    ("bogus file cert/o6.txt", m_bogus_file, "FAIL", "COMPLETENESS ERROR: order 6"),
    ("INDEX.txt altered", m_index, "FAIL", "INDEX.txt does not agree"),
    ("BIJ line with a target that is not its representative", m_wrong_target, "FAIL", "CERTIFICATE FORMAT ERROR"),
    ("non-numeric entry in a BIJ line (order 224)", m_garbage, "FAIL", "CERTIFICATE FORMAT ERROR"),
    ("a group listed twice (order 72)", m_duplicate, "FAIL", "COMPLETENESS ERROR: order 72"),
    ("a group moved to another order-multiset class (order 216)", m_moved_group, "FAIL",
     "COMPLETENESS ERROR: order 216"),
    ("control: false bijection between (288,610) and (288,621)", m_control_false_bijection, "FAIL",
     "BIJECTION ERROR: order 288"),
    ("control file deleted", m_control_missing, "FAIL", "PART 2 RESULT: NOT AS EXPECTED"),
]


def run_test(k):
    name, mut, expect, msg = TESTS[k]
    d = os.path.join(TMP, "t%02d" % k)
    shutil.copytree(os.path.join(HERE, "cert"), os.path.join(d, "cert"))
    shutil.copytree(os.path.join(HERE, "control"), os.path.join(d, "control"))
    mut(d)
    res = subprocess.run([GAP, "-q", "-A", "-b", os.path.join(HERE, "verify_minimality.g")], cwd=d,
                         stdin=subprocess.DEVNULL, capture_output=True, text=True)
    out = res.stdout.strip().split("\n")
    final = out[-1] if out else ""
    ok = final == "FINAL RESULT: " + expect and any(msg in line for line in out)
    shown = next((line.strip() for line in out if msg in line), "(expected message not found)")
    return k, name, expect, final, ok, shown[:150]


def main():
    shutil.rmtree(TMP, ignore_errors=True)
    os.makedirs(TMP)
    allok = True
    with ThreadPoolExecutor(max_workers=2) as ex:
        for k, name, expect, final, ok, shown in ex.map(run_test, range(len(TESTS))):
            allok = allok and ok
            print("test %2d: %-58s expected %s, got '%s' -> %s" % (k, name, expect, final, "ok" if ok else "WRONG"))
            print("         %s" % shown, flush=True)
    shutil.rmtree(TMP, ignore_errors=True)
    print("ALL %d TESTS BEHAVED AS EXPECTED" % len(TESTS) if allok else "SOME TESTS DID NOT BEHAVE AS EXPECTED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
