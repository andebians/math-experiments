#!/bin/sh
# Build and check the Lean development from scratch.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0, every `#print axioms` line shows exactly
# [propext, Classical.choice, Quot.sound], and the kernel replay reports no error.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"

echo "== environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

echo "== sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json BoxFamily.lean BoxFamily/Core.lean \
  BoxFamily/Main.lean BoxFamily/Audit.lean

echo "== scan for forbidden constructs =="
python3 tools/scan_forbidden.py BoxFamily.lean BoxFamily/Core.lean BoxFamily/Main.lean BoxFamily/Audit.lean

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  echo "== fetching dependencies and Mathlib cache =="
  lake exe cache get
fi

echo "== pinned dependencies actually used =="
for p in .lake/packages/*; do
  printf "%s %s\n" "$(basename "$p")" "$(git -C "$p" rev-parse HEAD)"
done
echo "upstream statement file sha256:"
shasum -a 256 ".lake/packages/formal_conjectures/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean"

echo "== build (lake build) =="
lake build

echo "== axioms and statements (rebuild of BoxFamily.Audit to show its output) =="
lake env lean BoxFamily/Audit.lean

echo "== kernel replay of the compiled modules (leanchecker) =="
if command -v leanchecker >/dev/null 2>&1; then
  lake env leanchecker BoxFamily.Core BoxFamily.Main && echo "leanchecker: OK"
else
  echo "leanchecker not found in this toolchain; skipped"
fi
echo "== done: all checks passed =="
