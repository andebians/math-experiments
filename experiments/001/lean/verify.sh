#!/bin/sh
# Build and check the Lean development of experiment 001 (added in version 2, 9 December 2026;
# the module GridHP/Consecutive.lean and its three statements were added in version 3).
#
#   ./verify.sh               fetch the pinned dependencies and the prebuilt Mathlib files
#                             (network needed), then build and check everything
#   SKIP_CACHE=1 ./verify.sh  skip the download (dependencies already in .lake/packages)
#
# Needs elan (https://github.com/leanprover/elan); the toolchain leanprover/lean4:v4.33.1 named in
# lean-toolchain is installed by elan on first use.  The download consists of git clones of
# Mathlib v4.33.1 and its dependencies, pinned in lake-manifest.json, and of the prebuilt Mathlib
# files fetched by `lake exe cache get`.  If that step stops, run ./verify.sh again: lake keeps what
# it has already fetched.  Mathlib itself is not compiled here.  Step 8, the kernel replay, takes
# most of the time and needs several gigabytes of memory; README.md gives the figures of a test run.
# Every step prints the time (UTC) at which it starts.
#
# Success criterion: exit status 0 and the last line "== done: all checks passed ==".  This means:
#   - a text scan finds none of the words sorry, sorryAx, admit, axiom, native_decide,
#     ofReduceBool, implemented_by, extern, unsafe, skipKernelTC in the sources (anywhere, comments
#     included; the decisive checks are those of steps 7 and 8);
#   - every dependency is checked out at the commit recorded in lake-manifest.json;
#   - `lake build` succeeds;
#   - the 13 main statements listed in GridHP.lean depend exactly on the axioms
#     propext, Classical.choice and Quot.sound;
#   - if `leanchecker` is available, the kernel replays every declaration of the 15 modules.
# If leanchecker is not available, the last line says that the replay was skipped.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
SRC=$(find GridHP.lean GridHP -name '*.lean' | sort)
MODULES=$(find GridHP -name '*.lean' | sort | sed -e 's/\.lean$//' -e 's#/#.#g')
MAIN="GridHP.exact_formula GridHP.optimal_iff_even GridHP.optimal_iff_odd GridHP.optimal_iff_two_odd GridHP.card_classes_eq GridHP.changes_eq_iff_consecutive GridHP.optimal_iff_even_consecutive Audit.lemma_step Audit.excess_spec Audit.ends_odd Audit.ends_two_odd Audit.optimal_iff_all Audit.exact_formula_lists"
AXIOMS="[propext, Classical.choice, Quot.sound]"
FORBIDDEN='sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|implemented_by|extern|unsafe|skipKernelTC'
step() {
  echo "== $1 =="
  date -u +"%Y-%m-%dT%H:%M:%SZ"
}

step "1. environment"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

step "2. sources (sha256)"
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json verify.sh $SRC

step "3. text scan of the sources for forbidden words"
set +e
grep -n -w -E "$FORBIDDEN" $SRC > "$TMP/scan.txt"
status=$?
set -e
if [ "$status" -eq 0 ]; then
  cat "$TMP/scan.txt"
  echo "forbidden word found (lines above)"
  exit 1
elif [ "$status" -ne 1 ]; then
  echo "grep failed (exit status $status)"
  exit 1
fi
echo "none of $(echo "$FORBIDDEN" | tr '|' ' ') found in $(echo "$SRC" | wc -l | tr -d ' ') files"

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  step "4. fetching the dependencies and the prebuilt Mathlib files"
  lake exe cache get
else
  step "4. download skipped (SKIP_CACHE=1)"
fi

step "5. dependencies against lake-manifest.json"
for p in .lake/packages/*; do
  printf "%s %s\n" "$(basename "$p")" "$(git -C "$p" rev-parse HEAD)"
done > "$TMP/revs.txt"
cat "$TMP/revs.txt"
python3 -I - "$TMP/revs.txt" <<'PY'
import json, sys
want = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
have = dict(line.split() for line in open(sys.argv[1]) if line.strip())
bad = [n for n in want if have.get(n) != want[n]]
if bad:
    sys.exit("not at the pinned commit: " + ", ".join(bad))
print(f"all {len(want)} dependencies at the commits of lake-manifest.json")
PY

step "6. build (lake build)"
lake build

step "7. axioms of the main statements"
lake env lean GridHP.lean > "$TMP/axioms.txt" 2>&1 || { cat "$TMP/axioms.txt"; echo "GridHP.lean: FAILED"; exit 1; }
cat "$TMP/axioms.txt"
for t in $MAIN; do
  n=$(grep -c "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$TMP/axioms.txt" || true)
  if [ "$n" != "1" ]; then
    echo "$t: expected one line with $AXIOMS, found $n"
    exit 1
  fi
done
if [ "$(grep -c "depends on axioms" "$TMP/axioms.txt")" != "13" ]; then
  echo "unexpected number of axiom lines"
  exit 1
fi
echo "all 13 main statements depend exactly on $AXIOMS"

step "8. kernel replay (leanchecker)"
if command -v leanchecker >/dev/null 2>&1; then
  # shellcheck disable=SC2086
  lake env leanchecker $MODULES
  echo "leanchecker: OK ($(echo "$MODULES" | wc -l | tr -d ' ') modules)"
  date -u +"%Y-%m-%dT%H:%M:%SZ"
  echo "== done: all checks passed =="
else
  echo "leanchecker not found on PATH"
  date -u +"%Y-%m-%dT%H:%M:%SZ"
  echo "== done: all checks passed, kernel replay skipped =="
fi
