#!/usr/bin/env python3
"""Check that the declarations copied into PowerMaps/Defs.lean from the formalisation of
arXiv:2609.20516 in google-deepmind/formal-papers-2026 (Papers/arxiv_2609_20516/Defs.lean) are
textually identical to the upstream ones (comments and whitespace are ignored).

Usage: python3 tools/compare_defs.py PATH_TO_UPSTREAM_Defs.lean [PATH_TO_PowerMaps/Defs.lean]
"""
import os
import re
import sys

NAMES = ["powerMapDigraph", "powerMapDigraph_adj", "nonempty_powerMapDigraph_iso_iff", "Rel₂",
         "rel₂_iff", "Rel₅", "rel₅_iff", "rel₅_iff_forall_equiv_zpow"]


def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def blocks(path):
    src = strip_comments(open(path, encoding="utf-8").read())
    res = {}
    for blk in re.split(r"\n\s*\n", src):
        blk = blk.strip()
        m = re.search(r"\b(def|theorem|lemma|abbrev)\s+([^\s({\[:]+)", blk)
        if m:
            res[m.group(2)] = re.sub(r"\s+", " ", blk)
    return res


here = os.path.dirname(os.path.abspath(__file__))
upstream = blocks(sys.argv[1])
mine = blocks(sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, "..", "PowerMaps", "Defs.lean"))
bad = 0
for name in NAMES:
    same = upstream.get(name) is not None and upstream.get(name) == mine.get(name)
    print("%-36s %s" % (name, "identical" if same else "DIFFERENT"))
    bad += 0 if same else 1
sys.exit(1 if bad else 0)
