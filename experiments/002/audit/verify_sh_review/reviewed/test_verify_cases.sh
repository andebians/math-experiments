#!/bin/sh
# Test of verify.sh in four cases (added on 9 December 2026). Run it after a successful
# ./verify.sh in this package directory, so that .lake/ holds the dependencies and the build:
#
#   tools/test_verify_cases.sh SCRIPT WORKDIR [CASES]
#
# SCRIPT is the verify.sh to be tested (./verify.sh, or an earlier version taken from git),
# WORKDIR a directory outside the package that does not exist yet, CASES a subset of "1 2 3 4"
# (default: all four). Each case runs SCRIPT with SKIP_CACHE=1 in its own copy of the package;
# the package itself is not changed. The copies are copy-on-write clones where the file system
# offers them (cp -c on APFS); otherwise each copy takes several gigabytes.
#
#   case 1  the package as it is: every check succeeds
#   case 2  a theorem `False`, "proved" by `True.intro`, is added to BoxFamily/Main.lean without
#           the kernel check (option debug.skipKernelTC, set by a metaprogram that the source
#           scan does not recognise); the build and the axioms do not show it, the replay does
#   case 3  the toolchain has no leanchecker: a copy of the toolchain without bin/leanchecker in
#           a separate ELAN_HOME, and a PATH without other Lean tools; run twice, 3a with the
#           elan proxy for leanchecker (as elan installs it), 3b without it
#   case 4  a theorem proved with sorryAx (which the source scan does not recognise) is added to
#           BoxFamily/Main.lean and listed in BoxFamily/Audit.lean
#
# Before a case is set up, `lake build --no-build` must find its copy up to date, so that no case
# rebuilds Mathlib. For each case the script prints the exit status of SCRIPT, whether its output
# contains the line "== done: all checks passed ==", and selected lines of the output, with the
# path of WORKDIR printed as WORKDIR (the full output is in WORKDIR/caseN.log). A correct
# verify.sh has exit status 0 and that line in case 1 only.
set -eu
[ $# -ge 2 ] || { echo "usage: tools/test_verify_cases.sh SCRIPT WORKDIR [CASES]"; exit 2; }
SCRIPT=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
PKG=$(cd "$(dirname "$0")/.." && pwd)
if [ -e "$2" ]; then echo "$2 already exists"; exit 2; fi
mkdir -p "$2"
WORK=$(cd "$2" && pwd)
case "$WORK/" in "$PKG"/*) echo "WORKDIR must be outside the package"; exit 2 ;; esac
CASES=${3:-"1 2 3 4"}
ELAN_DIR=${ELAN_HOME:-"$HOME/.elan"}
export PATH="$ELAN_DIR/bin:$PATH"
TC=$(sed 's#^leanprover/lean4:#leanprover--lean4---#' "$PKG/lean-toolchain")

copy() { cp -cRp "$1" "$2" 2>/dev/null || cp -Rp "$1" "$2"; }

run() {  # run SCRIPT for case $1 in the copy $2; further arguments are passed to env(1)
  n=$1; dir=$2; shift 2
  cp "$SCRIPT" "$dir/verify.sh"
  st=0
  (cd "$dir" && env "$@" SKIP_CACHE=1 sh ./verify.sh) > "$WORK/case$n.log" 2>&1 || st=$?
  if grep -qx "== done: all checks passed ==" "$WORK/case$n.log"; then seen=yes; else seen=no; fi
  echo "case $n: exit status $st; line \"== done: all checks passed ==\": $seen"
  echo "  lines of the output about leanchecker, the kernel, sorryAx and errors, and the last line:"
  { grep -E 'leanchecker|\(kernel\)|sorryAx\]|could not execute|^error|^axioms: ' "$WORK/case$n.log" || true
    tail -n 1 "$WORK/case$n.log" | sed 's/^/last: /'; } |
    awk -v w="$WORK" '{ while ((i = index($0, w)) > 0)
                          $0 = substr($0, 1, i - 1) "WORKDIR" substr($0, i + length(w))
                        print "    " $0 }'
}

echo "test of a verify.sh with sha256 $(shasum -a 256 < "$SCRIPT" | cut -c1-64)"
date -u +"%Y-%m-%dT%H:%M:%SZ"
for n in $CASES; do
  case $n in 1|2|3|4) ;; *) echo "unknown case $n"; exit 2 ;; esac
  copy "$PKG" "$WORK/case$n"
  if ! (cd "$WORK/case$n" && lake build --no-build) > "$WORK/case${n}_nobuild.log" 2>&1; then
    echo "case $n: not run, the copy is not up to date (see case${n}_nobuild.log)"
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
  3) home="$WORK/case3_home"
     mkdir -p "$home/.elan/bin" "$home/.elan/toolchains"
     for b in "$ELAN_DIR"/bin/*; do ln -s "$b" "$home/.elan/bin/$(basename "$b")"; done
     copy "$ELAN_DIR/toolchains/$TC" "$home/.elan/toolchains/$TC"
     rm "$home/.elan/toolchains/$TC/bin/leanchecker"
     if [ -f "$ELAN_DIR/settings.toml" ]; then cp "$ELAN_DIR/settings.toml" "$home/.elan/"; fi
     if (cd "$WORK/case3" && env -i HOME="$home" ELAN_HOME="$home/.elan" \
           PATH="$home/.elan/bin:/usr/bin:/bin" lake build --no-build) > "$WORK/case3_nobuild2.log" 2>&1
     then
       run 3a "$WORK/case3" -i HOME="$home" ELAN_HOME="$home/.elan" PATH=/usr/bin:/bin:/usr/sbin:/sbin
       rm -f "$home/.elan/bin/leanchecker"
       run 3b "$WORK/case3" -i HOME="$home" ELAN_HOME="$home/.elan" PATH=/usr/bin:/bin:/usr/sbin:/sbin
     else
       echo "case 3: not run, the copied toolchain would make lake rebuild (see case3_nobuild2.log)"
     fi ;;
  4) cat >> "$WORK/case4/BoxFamily/Main.lean" <<'EOF'

/-! Test of verify.sh, case 4 (tools/test_verify_cases.sh): a statement proved with sorryAx. -/
theorem BoxFamily.verifyTestSorry : (2 : Nat) + 2 = 4 := sorryAx _ false
EOF
     echo "#print axioms BoxFamily.verifyTestSorry" >> "$WORK/case4/BoxFamily/Audit.lean"
     run 4 "$WORK/case4" ;;
  esac
done
