#!/bin/sh
# Lean 4.34.1 build, axiom check and kernel replay (`leanchecker`) for `SpernerPowers`.
#   sh tools/verify_lean.sh
#   SKIP_FETCH=1 sh tools/verify_lean.sh   (dependencies and Mathlib cache already in .lake)
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
lean --version
if [ "${SKIP_FETCH:-0}" != 1 ]; then
  lake exe cache get
fi
echo "== lake build"
lake build
echo "== axioms"
lake env lean SpernerPowers/Audit.lean > "$TMP/axioms.txt" 2>&1 || { cat "$TMP/axioms.txt"; exit 1; }
cat "$TMP/axioms.txt"
python3 -I -B tools/check_axioms.py "$TMP/axioms.txt"
echo "== leanchecker"
lake env leanchecker -v SpernerPowers > "$TMP/replay.txt" 2>&1 || { cat "$TMP/replay.txt"; exit 1; }
cat "$TMP/replay.txt"
find SpernerPowers.lean SpernerPowers -name '*.lean' | sed -e 's/\.lean$//' -e 's#/#.#g' | sort > "$TMP/want.txt"
sed -n 's/^replaying //p' "$TMP/replay.txt" | sort > "$TMP/have.txt"
diff -u "$TMP/want.txt" "$TMP/have.txt"
echo "== Lean verification succeeded"
