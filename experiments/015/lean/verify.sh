#!/bin/sh
# Checks everything in this repository: the Python checks listed in certxiv.json, the Lean build,
# the axioms of the main statements, and a kernel replay of the package with leanchecker.
# Usage: sh verify.sh     (SKIP_FETCH=1 skips `lake exe cache get`)
# Exit status 0 only if every step succeeded.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
for c in checks/verify_1_hexagons.py checks/verify_2_sharp.py checks/verify_3_fields.py checks/verify_4_cubic.py checks/verify_5_planar.py; do
  echo "== python3 -I $c"
  python3 -I "$c"
done
lake env lean --version
if [ "${SKIP_FETCH:-0}" != 1 ]; then
  lake exe cache get
fi
echo "== lake build"
lake build
echo "== axioms"
out="$(lake env lean DistanceFields/Audit.lean)"
printf '%s\n' "$out"
n="$(printf '%s\n' "$out" | grep -c 'depends on axioms' || true)"
bad="$(printf '%s\n' "$out" | grep 'depends on axioms' | grep -vc 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' || true)"
if [ "$n" -lt 65 ] || [ "$bad" -ne 0 ]; then
  echo "axiom check failed: $n statements, $bad with other axioms"
  exit 1
fi
echo "== axioms of every theorem"
lake env lean tools/AllAxioms.lean
if grep -rnE '\bsorry\b|native_decide|^axiom ' DistanceFields.lean DistanceFields --include='*.lean' | grep -v 'Audit.lean'; then
  echo "forbidden token found"
  exit 1
fi
echo "== leanchecker"
replay="$(lake env leanchecker -v DistanceFields)"
printf '%s\n' "$replay"
expected="$(printf '%s\n' DistanceFields.lean DistanceFields/*.lean | sed 's|/|.|g;s|\.lean$||' | LC_ALL=C sort)"
actual="$(printf '%s\n' "$replay" | awk '/^replaying /{print $2}' | LC_ALL=C sort)"
if [ "$actual" != "$expected" ]; then
  echo "kernel replay module inventory mismatch"
  exit 1
fi
echo "== all steps succeeded"
