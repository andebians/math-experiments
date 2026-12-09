#!/bin/sh
# Build and check the Lean development from scratch.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0 and the last line `== done: all checks passed ==`. The script
# prints that line only after all checks have succeeded: the scan for forbidden constructs, the
# build, the check that every statement listed in BoxFamily/Audit.lean depends on exactly the
# axioms [propext, Classical.choice, Quot.sound] (tools/check_axioms.py), and the kernel replay
# with leanchecker. If a check fails, the script stops with a non-zero exit status; a toolchain
# without leanchecker counts as a failure.
#
# Corrected on 9 December 2026. The version of 8 December 2026 printed the last line with exit
# status 0 even when the replay failed or leanchecker was missing, and it did not check the
# axioms itself (tools/test_verify_cases.sh tests both versions).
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
audit_out=$(lake env lean BoxFamily/Audit.lean 2>&1) || {
  printf '%s\n' "$audit_out"
  echo "== stopped: BoxFamily/Audit.lean could not be checked =="
  exit 1
}
printf '%s\n' "$audit_out"

echo "== check of the axioms (tools/check_axioms.py) =="
printf '%s\n' "$audit_out" | python3 tools/check_axioms.py BoxFamily/Audit.lean || {
  echo "== stopped: the axioms differ from the expected ones =="
  exit 1
}

echo "== kernel replay of the compiled modules (leanchecker) =="
status=0
lake env leanchecker BoxFamily.Core BoxFamily.Main || status=$?
if [ "$status" -ne 0 ]; then
  echo "leanchecker: FAILED (exit status $status; the replay failed or leanchecker could not be run)"
  echo "== stopped: the kernel replay did not succeed =="
  exit 1
fi
echo "leanchecker: OK"
echo "== done: all checks passed =="
