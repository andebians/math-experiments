#!/bin/sh
# Build and check the Lean development from scratch.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0 and the last line `== done: all checks passed ==`. The script
# prints that line only after all of these checks have succeeded:
#   1. outside .lake, the package contains no symbolic link and no file or directory whose name
#      has characters other than ASCII letters, digits, `_`, `.` and `-`; every Lean file is
#      BoxFamily.lean or lies under BoxFamily/ (the replay in 5 covers every compiled module of
#      these names), and none contains a forbidden construct (tools/scan_forbidden.py, a first
#      filter);
#   2. every dependency is checked out at the revision pinned in lake-manifest.json, with a clean
#      working tree, and the upstream statement file has the SHA-256 given below
#      (tools/check_deps.py);
#   3. the build, after the package's own build directory .lake/build has been removed, so that
#      the library is compiled from the files checked in 1; after it, .lake/build/lib/lean must
#      contain no symbolic link and no compiled module (.olean file) outside the library;
#   4. each of the 11 statements named in STATEMENTS below (the statements listed in
#      BoxFamily/Audit.lean) depends on exactly the axioms propext, Classical.choice and
#      Quot.sound: the script writes a file of its own, .lake/verify_axioms.lean, with a
#      `#print axioms` command for each statement, and tools/check_axioms.py checks the output;
#   5. the kernel replay of all compiled modules of the library BoxFamily with leanchecker.
# Modules outside the library are used in compiled form and are not replayed. In a fresh clone,
# those of Mathlib and its dependencies come from the Mathlib cache, and those of
# formal-conjectures are compiled from its checked sources during the build; in a directory used
# before, compiled files of the dependencies that are already there may be used as they are.
# If a check fails, the script stops with a non-zero exit status; a toolchain without leanchecker
# counts as a failure. The checks do not cover changes to lean-toolchain, lakefile.toml or
# lake-manifest.json (for instance a further dependency): compare their SHA-256, printed first,
# with SHA256SUMS.
#
# Corrected on 9 December 2026. The version of 8 December 2026 printed the last line with exit
# status 0 even when the replay failed or leanchecker was missing, and it left the comparison of
# the axioms, revisions and hashes to the reader. Its recorded runs are not affected: both logs
# of 8 December 2026 show `leanchecker: OK`, exactly the three axioms for each of the 11
# statements, and the pinned revisions and hash. tools/test_verify_cases.sh tests both versions
# (logs/test_verify_cases_*.log).
if [ -n "${ZSH_VERSION:-}" ]; then emulate sh; fi  # if run with zsh: split words as sh does
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
STATEMENT=.lake/packages/formal_conjectures/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean
STATEMENT_SHA256=2f328778d00b9df53407d3bcd4a9143fd5b178c2799bf76f8e2195b385b40f01
STATEMENTS="BoxFamily.chk_all BoxFamily.minimality BoxFamily.special_tie BoxFamily.exactly_two_perm
  BoxFamily.exactly_two BoxFamily.main_theorem BoxFamily.not_unique BoxFamily.vol_squarefree
  BoxFamily.not_unique_282 BoxFamily.minimum_surface_box_unique_false
  BoxFamily.repo_statement_false"
AXIOM_FILE=.lake/verify_axioms.lean

echo "== environment =="
date -u +"%Y-%m-%dT%H:%M:%SZ"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

echo "== symbolic links and names in the package (outside .lake) =="
odd=$(LC_ALL=C find . \( -path ./.lake ! -type l \) -prune -o \
  \( -type l -o -name '*[!A-Za-z0-9_.-]*' \) -print)
if [ -n "$odd" ]; then
  printf '%s\n' "$odd"
  echo "== stopped: a symbolic link, or a name with characters other than A-Z a-z 0-9 _ . - =="
  exit 1
fi
echo "no symbolic link, and every name consists of A-Z a-z 0-9 _ . -"
LEAN_FILES=$(find . -path ./.lake -prune -o -name '*.lean' ! -type d -print | sed 's#^\./##' |
  LC_ALL=C sort)
set -f  # below, $LEAN_FILES is split into words but not expanded as a pattern

echo "== sources (sha256) =="
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json $LEAN_FILES

echo "== scan of the Lean files of the package for forbidden constructs =="
printf '%s\n' "$LEAN_FILES" | grep -qxF 'BoxFamily.lean' || {
  echo "== stopped: BoxFamily.lean not found =="
  exit 1
}
for f in $LEAN_FILES; do
  case $f in
    BoxFamily.lean | BoxFamily/*) ;;
    *) echo "$f lies outside BoxFamily.lean and BoxFamily/, so the replay would not cover it"
       echo "== stopped: a Lean file outside the library BoxFamily =="
       exit 1 ;;
  esac
done
python3 tools/scan_forbidden.py $LEAN_FILES
set +f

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

echo "== build (lake build), after removing the package's own build directory .lake/build =="
rm -rf .lake/build
lake build
extra=$(cd .lake/build/lib/lean && LC_ALL=C find . -type l -print -o \
  -name '*.olean' ! -path ./BoxFamily.olean ! -path './BoxFamily/*' -print)
if [ -n "$extra" ]; then
  printf '%s\n' "$extra"
  echo "== stopped: .lake/build/lib/lean holds a symbolic link or a module outside the library =="
  exit 1
fi
echo "compiled modules in .lake/build/lib/lean: only modules of the library BoxFamily"

echo "== axioms of the 11 statements: file $AXIOM_FILE, written by this script =="
rm -f "$AXIOM_FILE"
{
  echo "import BoxFamily"
  for s in $STATEMENTS; do echo "#print axioms $s"; done
  echo "#check @BoxFamily.main_theorem"
  echo "#check @BoxFamily.exactly_two"
  echo "#check @BoxFamily.repo_statement_false"
} > "$AXIOM_FILE"
cat "$AXIOM_FILE"
echo "== output of lake env lean $AXIOM_FILE =="
axiom_out=$(lake env lean "$AXIOM_FILE" 2>&1) || {
  printf '%s\n' "$axiom_out"
  echo "== stopped: $AXIOM_FILE could not be elaborated =="
  exit 1
}
printf '%s\n' "$axiom_out"

echo "== check of the axioms (tools/check_axioms.py) =="
printf '%s\n' "$axiom_out" | python3 tools/check_axioms.py $STATEMENTS || {
  echo "== stopped: the check of the axioms failed (see above) =="
  exit 1
}

echo "== kernel replay of all modules of the library BoxFamily (leanchecker) =="
rc=0
lake env leanchecker BoxFamily || rc=$?
if [ "$rc" -ne 0 ]; then
  echo "leanchecker: FAILED (exit status $rc; the replay failed or leanchecker could not be run)"
  echo "== stopped: the kernel replay did not succeed =="
  exit 1
fi
echo "leanchecker: OK"
echo "== done: all checks passed =="
