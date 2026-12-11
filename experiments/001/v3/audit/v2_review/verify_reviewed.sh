#!/bin/sh
# Build and check the Lean development of experiment 001 (added in version 2, 9 December 2026).
#
#   ./verify.sh               fetch the pinned dependencies and the prebuilt Mathlib files
#                             (network needed), then build and check everything
#   SKIP_CACHE=1 ./verify.sh  skip the download (dependencies already in .lake/packages)
#
# Needs elan (https://github.com/leanprover/elan); the toolchain leanprover/lean4:v4.33.1 named in
# lean-toolchain is installed by elan on first use.  The download consists of git clones of
# Mathlib v4.33.1 and its dependencies, pinned in lake-manifest.json, and of the prebuilt Mathlib
# files fetched by `lake exe cache get`.  If that step stops, run ./verify.sh again: lake keeps what
# it has already fetched.  Mathlib itself is not compiled here.
#
# Success criterion: exit status 0 and the last line "== done: all checks passed ==".  This means:
#   - the sources contain no sorry, admit, axiom declaration, native_decide, implemented_by,
#     extern or unsafe;
#   - every dependency is checked out at the commit recorded in lake-manifest.json;
#   - `lake build` succeeds;
#   - the ten main statements listed in GridHP.lean depend exactly on the axioms
#     propext, Classical.choice and Quot.sound;
#   - if `leanchecker` is available, the kernel replays every declaration of the 14 modules.
# If leanchecker is not available, the last line says that the replay was skipped.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
SRC=$(find GridHP.lean GridHP -name '*.lean' | sort)
MODULES=$(find GridHP -name '*.lean' | sort | sed -e 's/\.lean$//' -e 's#/#.#g')
MAIN="GridHP.exact_formula GridHP.optimal_iff_even GridHP.optimal_iff_odd GridHP.optimal_iff_two_odd Audit.lemma_step Audit.excess_spec Audit.ends_odd Audit.ends_two_odd Audit.optimal_iff_all Audit.exact_formula_lists"
AXIOMS="[propext, Classical.choice, Quot.sound]"

echo "== 1. environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

echo "== 2. sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json verify.sh $SRC

echo "== 3. scan of the sources for forbidden constructs =="
if grep -nE '(^|[^A-Za-z_.])(sorry|admit|native_decide|implemented_by|unsafe)([^A-Za-z_]|$)|^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*axiom[[:space:]]|@\[extern' $SRC; then
  echo "forbidden construct found (lines above)"
  exit 1
fi
echo "none found in $(echo "$SRC" | wc -l | tr -d ' ') files"

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  echo "== 4. fetching the dependencies and the prebuilt Mathlib files =="
  lake exe cache get
else
  echo "== 4. download skipped (SKIP_CACHE=1) =="
fi

echo "== 5. dependencies against lake-manifest.json =="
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

echo "== 6. build (lake build) =="
lake build

echo "== 7. axioms of the main statements =="
lake env lean GridHP.lean > "$TMP/axioms.txt" 2>&1 || { cat "$TMP/axioms.txt"; echo "GridHP.lean: FAILED"; exit 1; }
cat "$TMP/axioms.txt"
for t in $MAIN; do
  n=$(grep -c "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$TMP/axioms.txt" || true)
  if [ "$n" != "1" ]; then
    echo "$t: expected one line with $AXIOMS, found $n"
    exit 1
  fi
done
if [ "$(grep -c "depends on axioms" "$TMP/axioms.txt")" != "10" ]; then
  echo "unexpected number of axiom lines"
  exit 1
fi
echo "all 10 main statements depend exactly on $AXIOMS"

echo "== 8. kernel replay (leanchecker) =="
if command -v leanchecker >/dev/null 2>&1; then
  # shellcheck disable=SC2086
  lake env leanchecker $MODULES
  echo "leanchecker: OK ($(echo "$MODULES" | wc -l | tr -d ' ') modules)"
  date -u +"%Y-%m-%dT%H:%M:%SZ"
  echo "== done: all checks passed =="
else
  echo "leanchecker not found in this toolchain"
  date -u +"%Y-%m-%dT%H:%M:%SZ"
  echo "== done: all checks passed, kernel replay skipped =="
fi
