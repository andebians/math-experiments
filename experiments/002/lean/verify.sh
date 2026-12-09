#!/bin/sh
# Build and check the Lean development from scratch.
#
#   ./verify.sh               fetches the pinned dependencies and the Mathlib build cache
#                             (network needed), then builds and re-checks everything
#   SKIP_CACHE=1 ./verify.sh  skip the cache download (dependencies already in .lake/packages)
#
# Success criterion: exit status 0 and the last line `== done: all checks passed ==`. The script
# prints that line only after all of these checks have succeeded:
#   1. outside .lake, the package contains no symbolic link, no file or directory whose name has
#      characters other than ASCII letters, digits, `_`, `.` and `-`, and no name ending in .lean
#      with capitals (such as .LEAN, which Lean finds on a file system that ignores case); every
#      Lean file is BoxFamily.lean or lies under BoxFamily/ (the replay in 5 covers every compiled
#      module of these names), and none contains a forbidden construct (tools/scan_forbidden.py,
#      a first filter);
#   2. every dependency is checked out at the revision pinned in lake-manifest.json, with a clean
#      working tree, and the upstream statement file has the SHA-256 given below
#      (tools/check_deps.py);
#   3. the build, after the package's own build directory .lake/build has been removed, so that
#      the library is compiled from the files checked in 1; after it, .lake/build/lib/lean must
#      contain no symbolic link and no compiled module (.olean file) outside the library, and the
#      build directories of the dependencies no compiled module of the library and no program lean
#      or leanchecker (lake env would use these before the package's own modules and the
#      toolchain);
#   4. each of the 11 statements named in STATEMENTS below (the statements listed in
#      BoxFamily/Audit.lean) depends on exactly the axioms propext, Classical.choice and
#      Quot.sound: the script writes a file of its own, .lake/verify_axioms.lean, with a
#      `#print axioms` command for each statement, and tools/check_axioms.py checks the output;
#   5. the kernel replay of all compiled modules of the library BoxFamily with leanchecker.
# If a check fails, the script stops with a non-zero exit status; a toolchain without leanchecker
# counts as a failure. The Python programs in tools/ run in isolated mode (python3 -I), so that
# Python loads no module from tools/ or from the working directory and ignores PYTHON* variables.
#
# Limits. The checks guard against mistakes, not against a package prepared to deceive them. The
# last line is conclusive only for a run in a fresh clone of the published repository, without
# .lake. For any other copy, compare all of it with the published files before the run (every
# file, and no file more), or run it only in an account or container of its own. In detail:
#  - Lean code in the package's own modules runs during the build with the rights of the user.
#    Commands such as #eval and run_meta, which the scan does not reject, can run any program and
#    change any file the user may write, this script and tools/ included; for a package with such
#    code the last line proves nothing. The four Lean files of the published package contain no
#    such code.
#  - Modules outside the library are used in compiled form and are not replayed. In a fresh clone,
#    the modules of Mathlib and its dependencies come from the Mathlib cache, and those of
#    formal-conjectures are compiled from its checked sources during the build. In a directory
#    used before, the files under .lake/packages are used as they are: compiled modules there can
#    run code during the build, and modules and programs in the build directories of the
#    dependencies come before the package's own modules and the toolchain when the script runs
#    lean and leanchecker. The check in 3 excludes only the cases found in the review.
#  - The checks do not cover changes to lean-toolchain, lakefile.toml or lake-manifest.json (for
#    instance a further dependency); their SHA-256 is printed first.
#  - The checks concern the names and the axioms of the 11 statements, not what they state; the
#    #check lines in 4 print three of them for the reader.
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
odd=$(LC_ALL=C find . \( -path ./.lake ! -type l \) -prune -o \( -type l -o \
  -name '*[!A-Za-z0-9_.-]*' -o \( -name '*.[Ll][Ee][Aa][Nn]' ! -name '*.lean' \) \) -print)
if [ -n "$odd" ]; then
  printf '%s\n' "$odd"
  echo "== stopped: a symbolic link, a name with characters other than A-Z a-z 0-9 _ . -," \
    "or a name ending in .lean with capitals =="
  exit 1
fi
echo "no symbolic link, every name consists of A-Z a-z 0-9 _ . -, and none ends in .lean with" \
  "capitals"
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
python3 -I tools/scan_forbidden.py $LEAN_FILES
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
python3 -I tools/check_deps.py lake-manifest.json "$STATEMENT" "$STATEMENT_SHA256" || {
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
shadow=0
for d in .lake/packages/*/.lake/build; do
  for f in "$d/lib/lean/BoxFamily.olean" "$d/lib/lean/BoxFamily" "$d/bin/lean" \
      "$d/bin/leanchecker"; do
    if [ -e "$f" ] || [ -h "$f" ]; then echo "$f"; shadow=1; fi
  done
done
if [ "$shadow" -ne 0 ]; then
  echo "== stopped: a build directory of a dependency holds a module of the library BoxFamily" \
    "or a program lean or leanchecker, which lake env would use first =="
  exit 1
fi
echo "build directories of the dependencies: no module of the library, no program lean or" \
  "leanchecker"

echo "== axioms of the 11 statements: file $AXIOM_FILE, written by this script =="
rm -f "$AXIOM_FILE"
{
  echo "import BoxFamily"
  echo "/-! Written by verify.sh: the axioms of the 11 statements, and the types of three. -/"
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
printf '%s\n' "$axiom_out" | python3 -I tools/check_axioms.py $STATEMENTS || {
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
