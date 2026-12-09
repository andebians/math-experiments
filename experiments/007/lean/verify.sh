#!/bin/sh
# Build and check the Lean development of experiment 007 (revision 2).
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0.  This means: the forbidden-construct scan is clean, the
# generated axiom report is up to date and covers every theorem of the package, every
# `#print axioms` line of this package shows a subset of [propext, Classical.choice, Quot.sound],
# and the kernel replay (leanchecker) reports no error.  If leanchecker cannot be run (for
# instance because the toolchain has none) or reports an error, the script stops with exit
# status 1 (since 9 December 2026; before, a missing leanchecker was skipped).
#
# The announced statements are imported from the pinned mirror (see lakefile.toml) and are used
# only as hypotheses.  The upstream declarations `AbcInequalityRationals.statement` and
# `FueterPolyaExplicit.statement` are `sorry`; the build therefore prints two upstream warnings
# "declaration uses `sorry`".  The axiom report shows that no theorem of this package depends on
# them.
#
# At most LEAN_NUM_THREADS threads are used (default 4).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
MODS="Decode/Height.lean Decode/Sharp.lean Decode/SharpReal.lean Decode/Decoding.lean Decode/Tail.lean"
SRC="Decode.lean $MODS Decode/Audit.lean"
STATEMENTS="AbcInequalityRationals FueterPolyaExplicit"
mkdir -p logs

echo "== environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
lake --version
lean --version

echo "== sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json $SRC verify.sh tools/*.py tools/*.sh

echo "== scan for forbidden constructs =="
python3 tools/scan_forbidden.py $SRC

echo "== the axiom report covers every theorem (Decode/Audit.lean is up to date) =="
python3 tools/gen_audit.py $MODS | cmp - Decode/Audit.lean
echo "Decode/Audit.lean is identical to the output of tools/gen_audit.py"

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

echo "== axioms and statements (Decode/Audit.lean) =="
lake env lean Decode/Audit.lean > logs/axioms_report.txt 2>&1 || { cat logs/axioms_report.txt; exit 1; }
cat logs/axioms_report.txt
python3 tools/check_axioms.py logs/axioms_report.txt $MODS

echo "== kernel replay of the compiled modules (leanchecker) =="
# leanchecker replays every declaration of the listed modules through the kernel, on top of the
# environment given by their imports (the imports themselves, i.e. Mathlib and the statement
# files, are loaded and not replayed).  It prints one line per module with -v and exits with a
# non-zero status on any problem.
if lake env leanchecker -v Decode.Height Decode.Sharp Decode.SharpReal Decode.Decoding Decode.Tail
then
  echo "leanchecker: OK"
else
  echo "== stopped: the kernel replay did not succeed =="
  exit 1
fi
date -u +"%Y-%m-%dT%H:%M:%SZ"
echo "== done: all checks passed =="
