#!/bin/sh
# Build and check the Lean development from scratch.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Environment: LEAN_NUM_THREADS (default 4) limits the number of build threads;
#              CODE_DIR (default ../code) is the directory with the Python reference
#              implementation family_a.py / explicit_bijections.py (cross-check skipped if absent);
#              UPSTREAM_DEFS (default ../src/formal-papers/Defs.lean) is a copy of the file
#              Papers/arxiv_2609_20516/Defs.lean of google-deepmind/formal-papers-2026
#              (comparison of the copied definitions skipped if absent).
#
# Success criterion: exit status 0 and the last line `== done: all checks passed ==`; every
# `#print axioms` line shows a subset of [propext, Classical.choice, Quot.sound]; the kernel
# replay reports no error and the line `leanchecker: OK` is printed. If leanchecker cannot be
# run (for instance because the toolchain has none) or reports an error, the script stops with
# exit status 1 (since 9 December 2026; before, a missing leanchecker was skipped).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
CODE_DIR=${CODE_DIR:-"$HERE/../code"}
UPSTREAM_DEFS=${UPSTREAM_DEFS:-"$HERE/../src/formal-papers/Defs.lean"}
MODULES="PowerMaps.Defs PowerMaps.Q32 PowerMaps.Family PowerMaps.Presentation PowerMaps.NotRelTwo PowerMaps.RelFive PowerMaps.Main"
SOURCES="PowerMaps.lean PowerMaps/Defs.lean PowerMaps/Q32.lean PowerMaps/Family.lean PowerMaps/Presentation.lean PowerMaps/NotRelTwo.lean PowerMaps/RelFive.lean PowerMaps/Main.lean PowerMaps/Audit.lean"

echo "== environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
lake --version
lean --version

echo "== sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json $SOURCES \
  tools/scan_forbidden.py tools/check_axioms.py tools/compare_defs.py tools/CrossCheck.lean \
  tools/crosscheck.py tools/offline_clean_rebuild.sh verify.sh

echo "== scan for forbidden constructs =="
python3 tools/scan_forbidden.py $SOURCES tools/CrossCheck.lean

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  echo "== fetching dependencies and Mathlib cache =="
  lake exe cache get
fi

echo "== pinned dependencies actually used (revision in .lake/packages vs lake-manifest.json) =="
for p in .lake/packages/*; do
  name=$(basename "$p")
  have=$(git -C "$p" rev-parse HEAD)
  want=$(python3 -c "import json,sys; m=json.load(open('lake-manifest.json')); print([q['rev'] for q in m['packages'] if q['name']==sys.argv[1]][0])" "$name")
  if [ "$have" != "$want" ]; then echo "$name: revision mismatch ($have, pinned $want)"; exit 1; fi
  printf "%s %s ok\n" "$name" "$have"
done

echo "== build (lake build) =="
lake build

echo "== definitions, statements and axioms (PowerMaps/Audit.lean) =="
mkdir -p logs
lake env lean PowerMaps/Audit.lean > logs/audit_output.txt
cat logs/audit_output.txt
python3 tools/check_axioms.py logs/audit_output.txt 31

echo "== kernel replay of the compiled modules (leanchecker) =="
if lake env leanchecker $MODULES; then
  echo "leanchecker: OK"
else
  echo "== stopped: the kernel replay did not succeed =="
  exit 1
fi

echo "== cross-check of the Lean definitions against the Python reference =="
if [ -f "$CODE_DIR/family_a.py" ] && [ -f "$CODE_DIR/explicit_bijections.py" ]; then
  (cd "$CODE_DIR" && shasum -a 256 family_a.py explicit_bijections.py)
  lake env lean tools/CrossCheck.lean
  python3 -B tools/crosscheck.py "$CODE_DIR"
  rm -f logs/crosscheck_lean_values.txt
else
  echo "Python reference not found in $CODE_DIR; skipped"
fi
echo "== copied definitions vs. the upstream Defs.lean of the formalisation of arXiv:2609.20516 =="
if [ -f "$UPSTREAM_DEFS" ]; then
  (cd "$(dirname "$UPSTREAM_DEFS")" && shasum -a 256 "$(basename "$UPSTREAM_DEFS")")
  python3 -B tools/compare_defs.py "$UPSTREAM_DEFS"
else
  echo "upstream Defs.lean not found; skipped"
fi
echo "== done: all checks passed =="
