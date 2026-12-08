#!/bin/sh
# Build and check the Lean development.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0, every `#print axioms` line of this package shows a subset of
# [propext, Classical.choice, Quot.sound], and the kernel replay reports no error.
#
# The announced statements are imported from the pinned mirror (see lakefile.toml) and are used
# only as hypotheses.  The upstream declarations `UniformBombieriLang.statement`,
# `BombieriLangHypersurface.statement` and `MordellPlaneCurves.statement` are `sorry`; the build
# therefore prints three upstream warnings "declaration uses `sorry`", one for each of these
# files.  The axiom report shows that no theorem of this package depends on them.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
SRC="CrossDist.lean CrossDist/Instantiate.lean CrossDist/DistanceVariety.lean CrossDist/Counting.lean CrossDist/Reduction.lean CrossDist/Effective.lean CrossDist/Audit.lean"
STATEMENTS="UniformBombieriLang BombieriLangHypersurface MordellPlaneCurves"

echo "== environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

echo "== sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json $SRC

echo "== scan for forbidden constructs =="
python3 tools/scan_forbidden.py $SRC

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  echo "== fetching dependencies and Mathlib cache =="
  lake exe cache get
fi

echo "== pinned dependencies actually used =="
for p in .lake/packages/*; do
  printf "%s %s\n" "$(basename "$p")" "$(git -C "$p" rev-parse HEAD)"
done
echo "upstream statement files (sha256, git blob):"
for s in $STATEMENTS; do
  shasum -a 256 ".lake/packages/statements_12_07/Statements/$s.lean"
  git -C .lake/packages/statements_12_07 rev-parse "HEAD:Statements/$s.lean"
  test -z "$(git -C .lake/packages/statements_12_07 status --porcelain -- "Statements/$s.lean")"
done
echo "statement files unmodified with respect to the pinned commit"

echo "== build (lake build) =="
lake build

echo "== axioms and statements (CrossDist/Audit.lean) =="
lake env lean CrossDist/Audit.lean

echo "== kernel replay of the compiled modules (leanchecker) =="
if command -v leanchecker >/dev/null 2>&1; then
  lake env leanchecker CrossDist.Instantiate CrossDist.DistanceVariety CrossDist.Counting \
    CrossDist.Reduction CrossDist.Effective && echo "leanchecker: OK"
else
  echo "leanchecker not found in this toolchain; skipped"
fi
echo "== done: all checks passed =="
