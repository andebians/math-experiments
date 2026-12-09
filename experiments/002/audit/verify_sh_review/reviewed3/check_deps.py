#!/usr/bin/env python3
"""Check the dependencies in the packages directory against lake-manifest.json.

    python3 tools/check_deps.py lake-manifest.json STATEMENT_FILE SHA256

Every package listed in the manifest must be a git checkout of its own (not a directory inside
another repository) at the pinned revision, with a clean working tree: `git status --porcelain`
prints nothing (build products that the package's .gitignore excludes do not count), and no
tracked file is flagged skip-worktree or assume-unchanged, flags that would hide changes from
`git status`.  STATEMENT_FILE must have the given SHA-256.  Prints each deviation and a summary
line; exit status 1 if there is a deviation.  Used by verify.sh.
"""
import hashlib
import json
import os
import subprocess
import sys

manifest_path, statement, want = sys.argv[1], sys.argv[2], sys.argv[3]
with open(manifest_path, encoding="utf-8") as fh:
    manifest = json.load(fh)
packages_dir = manifest.get("packagesDir") or ".lake/packages"
packages = manifest.get("packages", [])


def git(path, *args):
    try:
        r = subprocess.run(["git", "-C", path] + list(args), stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, universal_newlines=True)
    except OSError as e:
        return 127, "git could not be run (%s)" % e.strerror
    return r.returncode, r.stdout.strip()


bad = []
if not packages:
    bad.append("no package listed in %s" % manifest_path)
for p in packages:
    name = p.get("name", "?")
    path = os.path.join(packages_dir, name)
    if p.get("type") != "git" or not p.get("rev"):
        bad.append("%s: not a git package with a pinned revision" % name)
        continue
    rc, top = git(path, "rev-parse", "--show-toplevel")
    if rc != 0 or not os.path.isdir(path) or not os.path.samefile(top, path):
        bad.append("%s: %s is not a git checkout of its own" % (name, path))
        continue
    rc, head = git(path, "rev-parse", "HEAD")
    if rc != 0 or head != p["rev"]:
        bad.append("%s: checked out at %s, pinned %s" % (name, head if rc == 0 else "(none)", p["rev"]))
        continue
    rc, status = git(path, "status", "--porcelain")
    if rc != 0:
        bad.append("%s: git status failed" % name)
    elif status:
        bad.append("%s: working tree not clean (%d line(s) of git status)"
                   % (name, len(status.splitlines())))
    rc, listing = git(path, "ls-files", "-v")
    if rc != 0:
        bad.append("%s: git ls-files failed" % name)
    else:
        flagged = [l for l in listing.split("\n") if l and not l.startswith("H ")]
        if flagged:
            bad.append("%s: %d tracked file(s) flagged skip-worktree or assume-unchanged"
                       % (name, len(flagged)))
try:
    with open(statement, "rb") as fh:
        got = hashlib.sha256(fh.read()).hexdigest()
except OSError as e:
    got = "unreadable (%s)" % e.strerror
if got != want:
    bad.append("%s: sha256 %s, expected %s" % (statement, got, want))

for b in bad:
    print("dependencies: " + b)
if bad:
    print("dependencies: FAILED (%d deviation(s))" % len(bad))
    sys.exit(1)
print("dependencies: OK (%d packages at the pinned revisions with clean working trees; "
      "statement file sha256 as expected)" % len(packages))
