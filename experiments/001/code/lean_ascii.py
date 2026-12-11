#!/usr/bin/env python3
"""Produce the ASCII renderings of the Lean definitions and statements shown in Section 8 of the
note, directly from the Lean sources, and (with --check FILE.tex) verify that the verbatim blocks
of the note between the markers %%LEAN:<name>:BEGIN / %%LEAN:<name>:END are identical to them.

Usage:  python3 lean_ascii.py LEAN_DIR                 print the four blocks
        python3 lean_ascii.py LEAN_DIR --check NOTE    compare with the note (exit code 1 if different)
        python3 lean_ascii.py LEAN_DIR --write NOTE    replace the blocks in the note

LEAN_DIR is the directory that contains Upper.lean, Main.lean, Extremal.lean and Consecutive.lean
(the last one and the block "cons" were added in version 3).
Only the unicode symbols are transliterated; nothing else is changed, and proofs are cut off at
the final ":= by" of each statement.
"""
import os
import re
import sys

TRANS = [("ℕ", "N"), ("ℤ", "Z"), ("∑", "sum"), ("∏", "prod"), ("∀", "forall"), ("∃", "exists"),
         ("∧", "/\\"), ("≤", "<="), ("≠", "!="), ("→", "->"), ("↔", "<->"), ("¬", "Not")]

DEFS = [("Upper.lean", "variable", None), ("Upper.lean", "def", "X"), ("Upper.lean", "def", "W"),
        ("Upper.lean", "def", "dist1"), ("Upper.lean", "def", "E"), ("Upper.lean", "def", "cls"),
        ("Upper.lean", "def", "S"), ("Main.lean", "def", "excess"), ("Main.lean", "def", "lengths"),
        ("Extremal.lean", "def", "loss2")]
MAIN = [("Main.lean", "theorem", "exact_formula")]
EXT = [("Extremal.lean", "theorem", "optimal_iff_even"), ("Extremal.lean", "theorem", "optimal_iff_odd"),
       ("Extremal.lean", "theorem", "optimal_iff_two_odd")]
CONS = [("Consecutive.lean", "theorem", "card_classes_eq"),
        ("Consecutive.lean", "theorem", "changes_eq_iff_consecutive")]
BLOCKS = [("defs", DEFS), ("main", MAIN), ("ext", EXT), ("cons", CONS)]


def ascii_of(text):
    for a, b in TRANS:
        text = text.replace(a, b)
    bad = sorted({ch for ch in text if ord(ch) > 126})
    if bad:
        raise SystemExit(f"untransliterated characters: {bad}")
    return text


def extract(lean_dir, fname, kind, name):
    lines = open(os.path.join(lean_dir, fname), encoding="utf-8").read().split("\n")
    if kind == "variable":
        hits = [l for l in lines if l.startswith("variable ")]
        return [hits[0]]
    start = [i for i, l in enumerate(lines) if re.match(rf"{kind} {re.escape(name)}\b", l)]
    if len(start) != 1:
        raise SystemExit(f"{fname}: {kind} {name}: {len(start)} matches")
    out = []
    for l in lines[start[0]:]:
        if kind == "def" and l.strip() == "":
            break
        if kind == "theorem" and l.rstrip().endswith(":= by"):
            out.append(l.rstrip()[: -len(":= by")].rstrip())
            break
        out.append(l.rstrip())
    return out


def block(lean_dir, items):
    out = []
    for fname, kind, name in items:
        out.extend(extract(lean_dir, fname, kind, name))
    text = ascii_of("\n".join(out))
    width = max(len(l) for l in text.split("\n"))
    if width > 97:
        raise SystemExit(f"line too long for the page: {width} characters")
    return text


def main():
    lean_dir = sys.argv[1]
    blocks = {name: block(lean_dir, items) for name, items in BLOCKS}
    if len(sys.argv) == 2:
        for name, text in blocks.items():
            print(f"--- {name}\n{text}")
        return
    mode, note = sys.argv[2], sys.argv[3]
    s = open(note, encoding="utf-8").read()
    ok = True
    for name, text in blocks.items():
        b, e = f"%%LEAN:{name}:BEGIN\n", f"%%LEAN:{name}:END\n"
        i, j = s.index(b) + len(b), s.index(e)
        want = "\\begin{verbatim}\n" + text + "\n\\end{verbatim}\n"
        if mode == "--write":
            s = s[:i] + want + s[j:]
        elif s[i:j] != want:
            ok = False
            print(f"block {name} differs from the Lean source")
    if mode == "--write":
        open(note, "w", encoding="utf-8").write(s)
        print("blocks written")
    else:
        print("all blocks identical to the Lean sources" if ok else "MISMATCH")
        sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
