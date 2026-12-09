#!/bin/sh
# Build and check the Lean development from scratch.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0 and the last line `== done: all checks passed ==`. The script
# prints that line only after all of these checks have succeeded:
#   1. the scan of the four Lean files of the package for forbidden constructs (a first filter);
#   2. every dependency is checked out at the revision pinned in lake-manifest.json, with a clean
#      working tree, and the upstream statement file has the SHA-256 given below
#      (tools/check_deps.py);
#   3. the build;
#   4. each of the 11 statements listed in BoxFamily/Audit.lean depends on exactly the axioms
#      propext, Classical.choice and Quot.sound (tools/check_axioms.py);
#   5. the kernel replay of the compiled modules BoxFamily.Core and BoxFamily.Main with
#      leanchecker (Mathlib and formal-conjectures are used in compiled form, not replayed).
# If a check fails, the script stops with a non-zero exit status; a toolchain without leanchecker
# counts as a failure.
#
# Corrected on 9 December 2026. The version of 8 December 2026 printed the last line with exit
# status 0 even when the replay failed or leanchecker was missing, and it left the comparison of
# the axioms, revisions and hashes to the reader. Its recorded runs are not affected: both logs
# of 8 December 2026 show `leanchecker: OK` and exactly the three axioms for each of the 11
# statements. tools/test_verify_cases.sh tests both versions (logs/test_verify_cases_*.log).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
STATEMENT=.lake/packages/formal_conjectures/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean
STATEMENT_SHA256=2f328778d00b9df53407d3bcd4a9143fd5b178c2799bf76f8e2195b385b40f01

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
shasum -a 256 "$STATEMENT"

echo "== check of the dependencies (tools/check_deps.py) =="
python3 tools/check_deps.py lake-manifest.json "$STATEMENT" "$STATEMENT_SHA256" || {
  echo "== stopped: the dependencies differ from the pinned ones =="
  exit 1
}

echo "== build (lake build) =="
lake build

echo "== axioms and statements (BoxFamily/Audit.lean, elaborated again to show its output) =="
audit_out=$(lake env lean BoxFamily/Audit.lean 2>&1) || {
  printf '%s\n' "$audit_out"
  echo "== stopped: BoxFamily/Audit.lean could not be elaborated =="
  exit 1
}
printf '%s\n' "$audit_out"

echo "== check of the axioms (tools/check_axioms.py) =="
printf '%s\n' "$audit_out" | python3 tools/check_axioms.py BoxFamily/Audit.lean 11 || {
  echo "== stopped: the check of the axioms failed (see above) =="
  exit 1
}

echo "== kernel replay of BoxFamily.Core and BoxFamily.Main (leanchecker) =="
rc=0
lake env leanchecker BoxFamily.Core BoxFamily.Main || rc=$?
if [ "$rc" -ne 0 ]; then
  echo "leanchecker: FAILED (exit status $rc; the replay failed or leanchecker could not be run)"
  echo "== stopped: the kernel replay did not succeed =="
  exit 1
fi
echo "leanchecker: OK"
echo "== done: all checks passed =="
