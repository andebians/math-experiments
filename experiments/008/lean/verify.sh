#!/bin/sh
# Build and check the Lean development (revision 3).
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#   SKIP_CONE=1 ./verify.sh   skip step 10 (replay of the whole dependency cone; some minutes)
#
# The script stops with a non-zero exit status at the first step that fails.  The last line
# "== done: all checks passed ==" is printed only if every step has succeeded; if SKIP_CONE=1
# was given, the last line says so.
#
# What is compiled here and what is not.  `lake build` compiles the modules of this package and
# the announced statement files that they import.  Mathlib and the other dependencies are not
# compiled: their .olean files are downloaded by `lake exe cache get` (or are already present).
# Step 10 sends every declaration of those files that this package depends on to the kernel
# again, starting from an empty environment.
#
# The announced statements are imported from the pinned mirror (see lakefile.toml) and are used
# only as hypotheses.  The upstream declarations `UniformBombieriLang.statement`,
# `BombieriLangHypersurface.statement`,
# `MordellPlaneCurves.statement`,
# `BombieriLangHeights.statement`
# are `sorry`; the build therefore prints one upstream warning "declaration uses `sorry`" for
# each of these files.  Steps 8 to 10 show that no declaration of this package depends on them.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
SRC=$(ls CrossDist.lean CrossDist/*.lean)
TOOLS=$(ls tools/*)
STATEMENTS="UniformBombieriLang BombieriLangHypersurface MordellPlaneCurves BombieriLangHeights"
MODULES="CrossDist.Basic CrossDist.Multiquadratic CrossDist.SqDistIndep CrossDist.DistanceIdeal CrossDist.Moebius CrossDist.RealCircles CrossDist.MoebiusCount CrossDist.AdaptedCount CrossDist.AdaptedWitness CrossDist.Links CrossDist.Counting CrossDist.CurveCombinatorics CrossDist.SevenAnchors CrossDist.CubicLemma CrossDist.FourFour CrossDist.CircleExample CrossDist.CollinearExample CrossDist.Roadmap CrossDist.Rev10Identities CrossDist.Instantiate CrossDist.DistanceVariety CrossDist.Reduction CrossDist.Effective CrossDist.SpecialSet"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

echo "== 1. environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

echo "== 2. sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json verify.sh $SRC $TOOLS

echo "== 3. scan of the sources for forbidden constructs (tools/scan_forbidden.py) =="
python3 tools/scan_forbidden.py $SRC

echo "== 4. import graph (tools/check_imports.py) =="
python3 tools/check_imports.py

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  echo "== 5. fetching dependencies and Mathlib cache =="
  lake exe cache get
else
  echo "== 5. download of the Mathlib cache skipped (SKIP_CACHE=1) =="
fi

echo "== 6. dependencies: checkouts against lake-manifest.json (tools/check_pins.py) =="
python3 tools/check_pins.py $STATEMENTS

echo "== 7. build (lake build) =="
lake build
echo "modules compiled in this run: the lines 'Built ...' above (none if the build directory"
echo "was up to date).  Number of .olean files per package after the build:"
for p in .lake/packages/*; do
  printf "  %-18s %6s\n" "$(basename "$p")" "$(find "$p/.lake/build/lib" -name '*.olean' 2>/dev/null | wc -l | tr -d ' ')"
done
printf "  %-18s %6s\n" "crossdist" "$(find .lake/build/lib -name '*.olean' | wc -l | tr -d ' ')"

echo "== 8. axioms and statements in readable form =="
echo "-- unconditional part (CrossDist/AuditUnconditional.lean)"
if ! lake env lean CrossDist/AuditUnconditional.lean > "$TMP/audit_u.out" 2>&1; then
  cat "$TMP/audit_u.out"; echo "AuditUnconditional.lean: FAILED"; exit 1
fi
cat "$TMP/audit_u.out"
python3 tools/check_axiom_report.py "$TMP/audit_u.out"
echo "-- conditional part (CrossDist/Audit.lean)"
if ! lake env lean CrossDist/Audit.lean > "$TMP/audit_c.out" 2>&1; then
  cat "$TMP/audit_c.out"; echo "Audit.lean: FAILED"; exit 1
fi
cat "$TMP/audit_c.out"
python3 tools/check_axiom_report.py "$TMP/audit_c.out" UniformBombieriLang.statement BombieriLangHypersurface.statement MordellPlaneCurves.statement BombieriLangHeights.statement

echo "== 9. axiom audit over all constants of the package (tools/AxiomAudit.lean) =="
lake env lean tools/AxiomAudit.lean

if [ "${SKIP_CONE:-0}" != "1" ]; then
  echo "== 10. kernel replay of the whole dependency cone from an empty environment (tools/ConeReplay.lean) =="
  lake env lean tools/ConeReplay.lean 2>/dev/null
else
  echo "== 10. SKIPPED (SKIP_CONE=1): kernel replay of the whole dependency cone =="
fi

echo "== 11. kernel replay of the compiled modules (leanchecker, one process for each module) =="
if ! command -v leanchecker >/dev/null 2>&1; then
  echo "leanchecker not found in this toolchain: the kernel replay was NOT done"
  exit 1
fi
count=0
for m in $MODULES; do
  if lake env leanchecker "$m"; then
    echo "leanchecker $m: OK"
  else
    echo "leanchecker $m: FAILED"
    exit 1
  fi
  count=$((count + 1))
done
echo "leanchecker: OK ($count modules)"

if [ "${SKIP_CONE:-0}" != "1" ]; then
  echo "== done: all checks passed =="
else
  echo "== done: all checks passed, EXCEPT step 10, which was skipped =="
fi
