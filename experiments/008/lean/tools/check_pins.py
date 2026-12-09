#!/usr/bin/env python3
"""Compare the dependency checkouts in .lake/packages with lake-manifest.json.

For every package of the manifest: the checked-out commit must be the pinned `rev`, and the
working tree must be clean.  For the statement files named on the command line: the file in the
working tree must be byte-identical to the file of the pinned commit (git blob hash).  A package
directory that the manifest does not list is an error.  Exit status 1 otherwise.
"""
import hashlib
import json
import os
import subprocess
import sys

root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
pkgs = os.path.join(root, ".lake", "packages")


def git(path, *args):
    return subprocess.run(["git", "-C", path] + list(args), capture_output=True, text=True,
                          check=True).stdout.strip()


manifest = json.load(open(os.path.join(root, "lake-manifest.json"), encoding="utf-8"))
bad = 0
names = set()
for q in manifest["packages"]:
    name, rev = q["name"], q["rev"]
    names.add(name)
    path = os.path.join(pkgs, name)
    if not os.path.isdir(path):
        print("%-18s MISSING" % name)
        bad += 1
        continue
    have = git(path, "rev-parse", "HEAD")
    dirty = git(path, "status", "--porcelain")
    note = "= lake-manifest.json" if have == rev else "DIFFERS from lake-manifest.json (%s)" % rev
    if dirty:
        note += ", WORKING TREE NOT CLEAN"
    print("%-18s %s %s" % (name, have, note))
    if have != rev or dirty:
        bad += 1
for d in sorted(os.listdir(pkgs)):
    if d not in names and os.path.isdir(os.path.join(pkgs, d)):
        print("%-18s not listed in lake-manifest.json" % d)
        bad += 1
st = os.path.join(pkgs, "statements_12_07")
print("upstream statement files (sha256, git blob of the file, git blob at the pinned commit):")
for s in sys.argv[1:]:
    rel = "Statements/%s.lean" % s
    data = open(os.path.join(st, rel), "rb").read()
    blob = git(st, "hash-object", rel)
    want = git(st, "rev-parse", "HEAD:" + rel)
    print("  %s %s %s %s" % (hashlib.sha256(data).hexdigest(), rel, blob,
                             "= pinned" if blob == want else "DIFFERS from pinned %s" % want))
    if blob != want:
        bad += 1
print("pin check: %s" % ("OK" if not bad else "%d problem(s)" % bad))
sys.exit(1 if bad else 0)
