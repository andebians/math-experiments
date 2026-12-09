#!/bin/sh
# Test of verify.sh in five cases (added on 9 December 2026). Run it after a successful
# ./verify.sh in this package directory, so that .lake/ holds the dependencies and the build:
#
#   tools/test_verify_cases.sh SCRIPT WORKDIR [CASES]
#
# SCRIPT is the verify.sh to be tested (./verify.sh, or an earlier version taken from git),
# WORKDIR a new directory outside the package (its parent directory must exist), CASES a subset
# of "1 2 3 4 5" (default: all five; each case at most once). Each case runs SCRIPT with
# SKIP_CACHE=1 in its own copy of the package:
#
#   case 1  the package as it is: every check succeeds
#   case 2  a theorem `False`, "proved" by `True.intro`, is added to BoxFamily/Main.lean without
#           the kernel check (option debug.skipKernelTC, set by a metaprogram that the source
#           scan does not recognise); the build and the axioms do not show it, the replay does
#   case 3  the toolchain has no leanchecker: a copy of the toolchain without bin/leanchecker in
#           a separate ELAN_HOME, and a PATH without other Lean tools (python3, git and shasum
#           are linked into WORKDIR/case3_bin); run twice in the same copy, 3a with the elan
#           proxy for leanchecker (as elan installs it), 3b without it
#   case 4  a theorem proved with sorryAx (which the source scan does not recognise) is added to
#           BoxFamily/Main.lean and listed in BoxFamily/Audit.lean in place of BoxFamily.chk_all,
#           so that the file still lists 11 statements and sorryAx is the only defect
#   case 5  a module BoxFamily/VerifyTestExtra.lean with the construction of case 2 is added to
#           the library and imported by BoxFamily.lean; before the run, this test builds the
#           copy and runs leanchecker on that module alone (WORKDIR/case5_defect.log)
#
# Expected of a correct verify.sh: in case 1 exit status 0 and the last line
# "== done: all checks passed =="; in the other runs a non-zero exit status and no line
# containing "all checks passed". A run counts only if its output shows that the build succeeded
# and, in cases 2 to 5, that the defect of the case occurred: the kernel error of the replay
# (2), the error of elan or lake about the missing leanchecker (3a, 3b; or the message of the
# version of 8 December 2026 that leanchecker was not found), the report of sorryAx (4), or the
# kernel error about the added module in WORKDIR/case5_defect.log (5).
# For each run the script prints its exit status, whether the output contains "all checks
# passed", selected lines of the output (with the path of WORKDIR printed as WORKDIR) and the
# verdict; at the end a summary. Exit status 0 if every run was as expected, 1 otherwise.
#
# Before a case is set up, `lake build --no-build` must find its copy up to date, so that no case
# rebuilds Mathlib. The copies are copy-on-write clones where the file system offers them (cp -c
# on APFS); otherwise each copy, and the copy of the toolchain in case 3, takes several gigabytes.
# The script refuses to go on if a copy shares a directory or file that a case changes with the
# package or with the toolchain (for instance through a symbolic link). The package itself is not
# changed; elan records each copy in its list of known projects. WORKDIR is not removed
# afterwards; the full output of each run is in WORKDIR/caseN.log, neither abridged nor redacted
# (it can contain local paths, such as that of WORKDIR).
set -eu
usage="usage: tools/test_verify_cases.sh SCRIPT WORKDIR [CASES]"
[ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }
[ -f "$1" ] || { echo "no such file: $1" >&2; exit 2; }
d=$(cd -P "$(dirname "$1")" && pwd -P)
SCRIPT=$d/$(basename "$1")
PKG=$(cd -P "$(dirname "$0")/.." && pwd -P)
if [ -e "$2" ] || [ -L "$2" ]; then echo "$2 already exists" >&2; exit 2; fi
d=$(cd -P "$(dirname "$2")" 2>/dev/null && pwd -P) || {
  echo "the parent directory of $2 does not exist" >&2; exit 2; }
WORK=$d/$(basename "$2")
case "$WORK/" in "$PKG"/*) echo "WORKDIR must lie outside the package" >&2; exit 2 ;; esac
CASES=${3:-"1 2 3 4 5"}
listed=" "
for n in $CASES; do
  case $n in 1|2|3|4|5) ;; *) echo "unknown case $n" >&2; exit 2 ;; esac
  case $listed in *" $n "*) echo "case $n given twice" >&2; exit 2 ;; esac
  listed="$listed$n "
done
[ "$listed" != " " ] || { echo "no case given" >&2; exit 2; }
mkdir "$WORK"
ELAN_DIR=${ELAN_HOME:-"$HOME/.elan"}
export PATH="$ELAN_DIR/bin:$PATH"
TC=$(sed 's#^leanprover/lean4:#leanprover--lean4---#' "$PKG/lean-toolchain")

copy() {  # copy the directory $1 to the new path $2
  cp -cRp "$1" "$2" || { [ ! -e "$2" ] && cp -Rp "$1" "$2"; }
}

separate() {  # stop if the copy $1 shares with the package anything that a case changes
  for f in . .lake .lake/build BoxFamily BoxFamily.lean BoxFamily/Main.lean BoxFamily/Audit.lean \
           verify.sh; do
    if [ -L "$1/$f" ] || [ "$1/$f" -ef "$PKG/$f" ]; then
      echo "the copy $1 shares $f with the package; stopped" >&2
      exit 1
    fi
  done
}

failed=0; runs=0
run() {  # run SCRIPT for case $1 in the copy $2; further arguments are passed to env(1)
  n=$1; dir=$2; shift 2
  log=$WORK/case$n.log
  cp "$SCRIPT" "$dir/verify.sh"
  st=0
  (cd "$dir" && env "$@" SKIP_CACHE=1 sh ./verify.sh) > "$log" 2>&1 || st=$?
  if grep -q 'all checks passed' "$log"; then seen=yes; else seen=no; fi
  shown=yes
  grep -q 'Build completed successfully' "$log" || shown=no
  case $n in
    2) grep -qF "(kernel) declaration type mismatch, 'BoxFamily.verifyTestIllTyped'" "$log" ||
         shown=no ;;
    3a) grep -qF 'does not have the binary' "$log" || shown=no ;;
    3b) grep -qF "could not execute external process 'leanchecker'" "$log" ||
          grep -qF 'leanchecker not found' "$log" || shown=no ;;
    4) grep -qF "'BoxFamily.verifyTestSorry' depends on axioms: [sorryAx]" "$log" || shown=no ;;
    5) grep -qF "(kernel) declaration type mismatch, 'BoxFamily.verifyTestExtraIllTyped'" \
         "$WORK/case5_defect.log" || shown=no ;;
  esac
  if [ "$shown" = no ]; then
    verdict="NOT CONCLUSIVE (the output does not show the build and the defect of the case)"
  elif [ "$n" = 1 ]; then
    if [ "$st" -eq 0 ] && [ "$(tail -n 1 "$log")" = "== done: all checks passed ==" ]; then
      verdict="as expected"
    else
      verdict="NOT as expected"
    fi
  elif [ "$st" -ne 0 ] && [ "$seen" = no ]; then
    verdict="as expected"
  else
    verdict="NOT as expected"
  fi
  runs=$((runs + 1))
  [ "$verdict" = "as expected" ] || failed=$((failed + 1))
  echo "case $n: exit status $st; output contains \"all checks passed\": $seen"
  echo "  lines of the output about leanchecker, the kernel, sorryAx and errors, and the last line:"
  { grep -E 'leanchecker|\(kernel\)|sorryAx\]|could not execute|^error|^axioms: |^dependencies: ' \
      "$log" || true
    tail -n 1 "$log" | sed 's/^/last: /'; } |
    W=$WORK awk '{ w = ENVIRON["W"]
                   while (w != "" && (i = index($0, w)) > 0)
                     $0 = substr($0, 1, i - 1) "WORKDIR" substr($0, i + length(w))
                   print "    " $0 }'
  echo "  verdict: $verdict"
}

echo "test of a verify.sh with sha256 $(shasum -a 256 < "$SCRIPT" | cut -c1-64)"
date -u +"%Y-%m-%dT%H:%M:%SZ"
for n in $CASES; do
  copy "$PKG" "$WORK/case$n"
  separate "$WORK/case$n"
  if ! (cd "$WORK/case$n" && lake build --no-build) > "$WORK/case${n}_nobuild.log" 2>&1; then
    echo "case $n: not run, the copy is not up to date (see case${n}_nobuild.log)"
    failed=$((failed + 1))
    continue
  fi
  case $n in
  1) run 1 "$WORK/case1" ;;
  2) cat >> "$WORK/case2/BoxFamily/Main.lean" <<'EOF'

/-! Test of verify.sh, case 2 (tools/test_verify_cases.sh): a theorem whose proof does not
type-check, added to the environment without the kernel check. -/
open Lean in
run_meta withOptions (fun o => o.setBool (`debug ++ `skipKernelTC) true) do
  addDecl (.thmDecl { name := `BoxFamily.verifyTestIllTyped, levelParams := [],
                      type := mkConst ``False, value := mkConst ``True.intro })
EOF
     run 2 "$WORK/case2" ;;
  3) home="$WORK/case3_home"; bin="$WORK/case3_bin"; src="$ELAN_DIR/toolchains/$TC"
     if [ ! -d "$src" ] || [ -L "$src" ]; then
       echo "case 3: $src is not a directory of its own; stopped" >&2; exit 1
     fi
     mkdir -p "$home/.elan/bin" "$home/.elan/toolchains" "$bin"
     for b in "$ELAN_DIR"/bin/*; do ln -s "$b" "$home/.elan/bin/$(basename "$b")"; done
     for t in python3 git shasum; do
       p=$(command -v "$t") || { echo "case 3: $t not found" >&2; exit 1; }
       ln -s "$p" "$bin/$t"
     done
     copy "$src" "$home/.elan/toolchains/$TC"
     if [ -L "$home/.elan/toolchains/$TC" ] ||
        [ "$home/.elan/toolchains/$TC/bin/leanchecker" -ef "$src/bin/leanchecker" ]; then
       echo "case 3: the copy of the toolchain shares bin/leanchecker with it; stopped" >&2; exit 1
     fi
     rm -f "$home/.elan/toolchains/$TC/bin/leanchecker"
     if [ -f "$ELAN_DIR/settings.toml" ]; then cp "$ELAN_DIR/settings.toml" "$home/.elan/"; fi
     if (cd "$WORK/case3" && env -i HOME="$home" ELAN_HOME="$home/.elan" \
           PATH="$home/.elan/bin:/usr/bin:/bin" lake build --no-build) > "$WORK/case3_nobuild2.log" 2>&1
     then
       run 3a "$WORK/case3" -i HOME="$home" ELAN_HOME="$home/.elan" PATH="$bin:/usr/bin:/bin:/usr/sbin:/sbin"
       rm -f "$home/.elan/bin/leanchecker"
       run 3b "$WORK/case3" -i HOME="$home" ELAN_HOME="$home/.elan" PATH="$bin:/usr/bin:/bin:/usr/sbin:/sbin"
     else
       echo "case 3: not run, the copied toolchain would make lake rebuild (see case3_nobuild2.log)"
       failed=$((failed + 1))
     fi ;;
  4) cat >> "$WORK/case4/BoxFamily/Main.lean" <<'EOF'

/-! Test of verify.sh, case 4 (tools/test_verify_cases.sh): a statement proved with sorryAx. -/
theorem BoxFamily.verifyTestSorry : (2 : Nat) + 2 = 4 := sorryAx _ false
EOF
     a="$WORK/case4/BoxFamily/Audit.lean"
     sed 's/^#print axioms BoxFamily\.chk_all$/#print axioms BoxFamily.verifyTestSorry/' \
       "$a" > "$a.new"
     mv "$a.new" "$a"
     if [ "$(grep -cxF '#print axioms BoxFamily.verifyTestSorry' "$a")" != 1 ] ||
        grep -q 'BoxFamily\.chk_all' "$a"; then
       echo "case 4: BoxFamily/Audit.lean does not list BoxFamily.chk_all exactly once; stopped" >&2
       exit 1
     fi
     run 4 "$WORK/case4" ;;
  5) cat > "$WORK/case5/BoxFamily/VerifyTestExtra.lean" <<'EOF'
import BoxFamily.Core

/-! Test of verify.sh, case 5 (tools/test_verify_cases.sh): a module added to the library, with a
theorem whose proof does not type-check, added to the environment without the kernel check. -/
open Lean in
run_meta withOptions (fun o => o.setBool (`debug ++ `skipKernelTC) true) do
  addDecl (.thmDecl { name := `BoxFamily.verifyTestExtraIllTyped, levelParams := [],
                      type := mkConst ``False, value := mkConst ``True.intro })
EOF
     r="$WORK/case5/BoxFamily.lean"
     { echo "import BoxFamily.VerifyTestExtra"; cat "$r"; } > "$r.new"
     mv "$r.new" "$r"
     (cd "$WORK/case5" && lake build && lake env leanchecker BoxFamily.VerifyTestExtra) \
       > "$WORK/case5_defect.log" 2>&1 || true
     run 5 "$WORK/case5" ;;
  esac
done
if [ "$failed" -eq 0 ] && [ "$runs" -gt 0 ]; then
  echo "== result: all $runs runs as expected =="
else
  echo "== result: $failed of the requested runs not as expected, not conclusive or not run =="
  exit 1
fi
