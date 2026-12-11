#!/usr/bin/env python3
"""Check of the data files that Jiajun Yuan (arXiv:2611.19908) sent with his checks of this experiment.

J. Yuan sent the archive yuan_checks/yuan-checks-2026-12-11.zip on 11 December 2026, a corrected form of
the archive he had sent on 10 December, which it replaces at his request; it is published unchanged
with his permission, and yuan_checks/files/ holds its 19 files.  This program does not run his
programs and does not import anything from his files.  It reads his data files as text and checks
them against the results of this experiment, using nothing but |x - y| on the coordinates:

  0. the archive: its SHA-256 checksum and size are those stated in his message, and every file of
     yuan_checks/files/ is byte-identical to the entry of the archive with the same name;
  1. results_upto24.txt, exact maxima computed with his programme hk.c, which according to his README
     is adapted from code/heldkarp.c: every value is compared with the formula of Theorem 1 (also his
     values of S, k and c) and with the exact maximum of logs/heldkarp_le22.log and
     logs/heldkarp_23_27.log for the same box; each line for a box above his limit must name a box
     with the stated number of points, more than 27;
  2. path235.txt, an ordering of the box 2 x 3 x 5: it must list every vertex exactly once; its
     length is computed and compared with the formula and with the length stated in the file, and
     the conditions of Theorem 10 are evaluated with the functions of code/char_check.py.  It is
     compared with the ordering that code/construct_v2.py outputs for this box, also after every
     reflection of the box and reversal.  The same ordering is written, 0-based, into the source
     of his verify235.py; the list is read there as a literal (ast.literal_eval of that one line,
     which executes nothing) and compared;
  3. ord_*.txt, orderings of eight further boxes: each file is compared byte for byte with the
     output of code/construct_v2.py --box for the same box; each ordering must list every vertex
     exactly once, its length is compared with the formula and with the length stated in the file,
     and the conditions of Theorem 10 are evaluated as in 2;
  4. the counts of optimal orderings that his README reports as the output of his ordcount.py are
     compared with the counts of the exhaustive enumeration in logs/char_check.log.
The numbers of lines, boxes and files are compared with those stated on the experiment page.

Usage (in the directory experiments/001):
  python3 code/check_yuan_data.py yuan_checks logs/heldkarp_le22.log logs/heldkarp_23_27.log \\
      logs/char_check.log
The last line of the output is ALL OK if every check passed.
"""
import ast
import hashlib
import os
import re
import subprocess
import sys
import zipfile
from itertools import product
from math import prod

sys.dont_write_bytecode = True  # no __pycache__ next to the programs
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from char_check import conds, setup  # noqa: E402

ARCHIVE = "yuan-checks-2026-12-11.zip"
ARCHIVE_SHA256 = "78000b965468b63261957d5e65548f5a15b26d5c45b473f194cef13a6d4aeabb"
ARCHIVE_SIZE = 12528
# as stated on the experiment page and in yuan_checks/README.md
EXPECTED = {"values": 47, "boxes": 44, "too large": 27, "max points": 27, "ord files": 8, "counts": 5}


def formula(dims):
    n_points = prod(dims)
    k = sum(1 for n in dims if n % 2 == 0)
    s = sum(n_points // n * (n * n // 2) for n in dims)
    if k == 0:
        c = 1
    elif len(dims) == 2 and k == 1 and 2 in dims:
        c = 2
    else:
        c = k + 2 ** (k - 1) - 1
    return s, k, c


def name(dims):
    return "x".join(map(str, dims))


def length(ordering):
    return sum(sum(abs(a - b) for a, b in zip(u, v)) for u, v in zip(ordering, ordering[1:]))


def construction(dims):
    """the output of code/construct_v2.py --box for this box, as bytes"""
    cmd = [sys.executable, "-I", "-B", os.path.join(HERE, "construct_v2.py"), "--box", *map(str, dims)]
    return subprocess.run(cmd, capture_output=True, check=True).stdout


def check_ordering(label, dims, ordering, stated):
    """ordering in 1-based coordinates; stated = the length given in the file"""
    box = set(product(*[range(1, n + 1) for n in dims]))
    perm = len(ordering) == len(box) and set(ordering) == box
    s, k, c = formula(dims)
    L = length(ordering) if perm else None
    cs = ()
    if perm:
        E, k2, verts, S2, two_odd, c2 = setup(tuple(dims))
        assert (S2, k2, c2) == (s, k, c)
        doubled = [tuple(2 * x - n - 1 for x, n in zip(v, dims)) for v in ordering]
        cs = conds(doubled, E, k, two_odd)
    ok = perm and L == s - c == stated and all(cs)
    print(f"  {label}: box {name(dims)}, {len(ordering)} vertices, every vertex exactly once: {perm}; "
          f"length {L}, S - c = {s - c}, stated in the file {stated}; "
          f"conditions of Theorem 10: {cs}  {'ok' if ok else 'FAIL'}")
    return ok


def main():
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    ydir, logs, charlog = sys.argv[1], sys.argv[2:4], sys.argv[4]
    fdir = os.path.join(ydir, "files")
    good = True

    print("0. the archive")
    zpath = os.path.join(ydir, ARCHIVE)
    data = open(zpath, "rb").read()
    h = hashlib.sha256(data).hexdigest()
    ok = h == ARCHIVE_SHA256 and len(data) == ARCHIVE_SIZE
    print(f"  {ARCHIVE}: {len(data)} bytes, SHA-256 {h}: as stated in his message: {ok}")
    good &= ok
    z = zipfile.ZipFile(zpath)
    entries = sorted(i.filename for i in z.infolist())
    present = sorted(os.listdir(fdir))
    same = entries == present and all(z.read(f) == open(os.path.join(fdir, f), "rb").read() for f in entries)
    print(f"  files/: {len(present)} files, byte-identical to the {len(entries)} entries of the archive: {same}")
    good &= same

    print("1. results_upto24.txt against the formula and the exact optima of this experiment")
    exact = {}
    for log in logs:
        for line in open(log, encoding="utf-8"):
            m = re.match(r"\s*(\d+(?:x\d+)*)\s+N=\s*\d+.*?\bM=\s*(\d+)", line)
            if m:
                exact[tuple(int(x) for x in m.group(1).split("x"))] = int(m.group(2))
    pat = re.compile(r"(\d+(?:x\d+)*)\s+N=(\d+)\s+DP=(\d+)\s+S=(\d+) k=(\d+) c=(\d+) pred=(\d+)\s+MATCH$")
    rows = skipped = 0
    boxes = set()
    compared = 0
    bad = []
    for line in open(os.path.join(fdir, "results_upto24.txt"), encoding="ascii"):
        line = line.rstrip("\n")
        m = pat.fullmatch(line)
        if not m:
            big = re.fullmatch(r"(\d+(?:x\d+)*)\s+N=(\d+) too large \(max 27\)", line)
            if big:
                bdims = tuple(int(x) for x in big.group(1).split("x"))
                if prod(bdims) != int(big.group(2)) or prod(bdims) <= 27:
                    bad.append(("box and number of points do not fit", line))
                skipped += 1
                continue
            bad.append(("unrecognised line", line))
            continue
        dims = tuple(int(x) for x in m.group(1).split("x"))
        n, dp, s, k, c, pred = (int(m.group(i)) for i in range(2, 8))
        rows += 1
        boxes.add(tuple(sorted(dims)))
        fs, fk, fc = formula(dims)
        if (n, s, k, c, pred, dp) != (prod(dims), fs, fk, fc, fs - fc, fs - fc):
            bad.append(("differs from the formula", line))
        key = tuple(sorted(dims))
        if key in exact:
            compared += 1
            if exact[key] != dp:
                bad.append((f"differs from the exact optimum {exact[key]}", line))
    maxn = max(prod(b) for b in boxes)
    counts = (rows, len(boxes), skipped, maxn) == tuple(EXPECTED[x] for x in ("values", "boxes", "too large", "max points"))
    print(f"  {rows} lines with a value ({len(boxes)} boxes up to the order of the sides, at most {maxn} points), "
          f"{skipped} lines 'too large', each naming a box with more than 27 points "
          f"(these numbers as stated on the experiment page: {counts}); "
          f"{compared} values compared with an exact optimum of this experiment; "
          f"all values, and his S, k and c, agree with the formula and with these optima: {not bad}")
    for why, line in bad:
        print(f"  FAIL ({why}): {line}")
    good &= not bad and compared == rows and counts

    print("2. path235.txt")
    text = open(os.path.join(fdir, "path235.txt"), encoding="ascii").read()
    path = [tuple(int(x) for x in t) for t in re.findall(r"^\((\d+),(\d+),(\d+)\)$", text, re.M)]
    stated = int(re.search(r"^Length = (\d+)$", text, re.M).group(1))
    dims = (2, 3, 5)
    good &= check_ordering("path235.txt", dims, path, stated)
    ours = [tuple(int(ch) for ch in w) for w in construction(dims).decode("ascii").split("\n")[0].split()]
    agree = 0
    for flips in product([0, 1], repeat=3):
        image = [tuple(n + 1 - x if f else x for x, n, f in zip(v, dims, flips)) for v in ours]
        for seq in (image, image[::-1]):
            agree = max(agree, sum(a == b for a, b in zip(path, seq)))
    ok = agree < len(path)
    print(f"  compared with the ordering that code/construct_v2.py outputs for 2x3x5, after each of the 8 "
          f"reflections of the box and reversal: at most {agree} of {len(path)} positions agree; "
          f"a different ordering: {ok}")
    good &= ok
    src = open(os.path.join(fdir, "verify235.py"), encoding="ascii").read()
    line = re.search(r"^path=(\[.*\])$", src, re.M).group(1)
    zero_based = [tuple(v) for v in ast.literal_eval(line)]
    same = zero_based == [tuple(x - 1 for x in v) for v in path]
    print(f"  the list written into verify235.py is the same ordering, 0-based: {same}")
    good &= same

    print("3. ord_*.txt")
    files = sorted((f for f in os.listdir(fdir) if re.fullmatch(r"ord_\d+(x\d+)*\.txt", f)),
                   key=lambda f: (f.count("x"), f))
    for f in files:
        dims = tuple(int(x) for x in f[4:-4].split("x"))
        raw = open(os.path.join(fdir, f), "rb").read()
        same = raw == construction(dims)
        print(f"  {f}: byte-identical to the output of code/construct_v2.py --box {' '.join(map(str, dims))}: {same}")
        good &= same
        first, second = raw.decode("ascii").split("\n")[:2]
        words = first.split()
        ok_words = all(w.isdigit() and len(w) == len(dims) for w in words)
        ordering = [tuple(int(ch) for ch in w) for w in words] if ok_words else []
        m = re.fullmatch(r"box \(([\d, ]+)\): length (\d+), formula (\d+), ok=True", second)
        if not (ok_words and m and tuple(int(x) for x in m.group(1).split(",")) == dims):
            print(f"  {f}: FAIL (unexpected format)")
            good = False
            continue
        s, k, c = formula(dims)
        good &= check_ordering(f, dims, ordering, int(m.group(2))) and int(m.group(3)) == s - c
    ok = len(files) == EXPECTED["ord files"]
    print(f"  {len(files)} files (as stated on the experiment page: {ok})")
    good &= ok

    print("4. counts of optimal orderings reported in his README against logs/char_check.log")
    ours = {}
    for line in open(charlog, encoding="utf-8"):
        m = re.match(r"\s*(\d+(?:x\d+)*): max=(\d+) S-c=\d+ optimal orderings=(\d+)\s+ok$", line)
        if m:
            ours.setdefault(m.group(1), set()).add((int(m.group(2)), int(m.group(3))))
    readme = open(os.path.join(fdir, "README.md"), encoding="ascii").read()
    reported = re.findall(r"(\d+x\d+(?:x\d+)*) N=(\d+) M=(\d+) count=(\d+)", readme)
    for box, n, mval, count in reported:
        theirs = (int(mval), int(count))
        ok = ours.get(box) == {theirs}
        print(f"  {box}: reported maximum {mval}, {count} optimal orderings; this experiment: "
              f"{sorted(ours.get(box, []))}  {'ok' if ok else 'FAIL'}")
        good &= ok
    good &= len(reported) == EXPECTED["counts"]

    print("ALL OK" if good else "FAILURES")


if __name__ == "__main__":
    main()
