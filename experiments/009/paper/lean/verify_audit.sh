#!/bin/sh
# Rebuild and audit the Lean development behind the manuscript.
#
# Run from experiments/009/paper as
#     sh lean/verify_audit.sh
# With elan, select the toolchain for this run by
#     ELAN_TOOLCHAIN=leanprover/lean4:v4.24.0 sh lean/verify_audit.sh
#
# The script
#   1. stops unless `lean` is Lean 4.24.0;
#   2. copies the 21 modules of ../checkpoint-2026-12-11 and lean/Audit.lean
#      into a temporary directory and scans all 22 files for constructs that
#      could weaken or bypass a proof;
#   3. compiles all 22 files with warnings treated as errors and with
#      automatic implicit arguments switched off;
#   4. checks that every `#print axioms` command was executed and that each
#      reported only propext, Classical.choice and Quot.sound.
# It leaves nothing behind. The Lean version is checked in the temporary
# directory, where the files are compiled, so that elan picks the same
# toolchain for the check and for the build.
set -eu

want=4.24.0
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../checkpoint-2026-12-11"
modules='Bridge Recovery Corners Bounds Split Transfer Balance Routes Converse Rational Equivalence Fixed Palette Rows Arcs CheckTerms Decode Filters Smooth Smoke Main'

build=$(mktemp -d "${TMPDIR:-/tmp}/audit-check.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
for module in $modules; do
    cp "$src/$module.lean" "$build/"
done
cp "$here/Audit.lean" "$build/"
cd "$build"

# 1. Version.
version=$(lean --version) || { echo 'lean was not found' >&2; exit 1; }
echo "$version"
case "$version" in
    *"version $want,"*) ;;
    *) echo "this script needs Lean $want" >&2; exit 1 ;;
esac

# 2. Scan.  A match anywhere, comments included, stops the script.
words='sorry|admit|axiom|native_decide|native|unsafe|extern|implemented_by|opaque|partial|set_option|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|attribute|initialize|builtin_initialize|run_cmd|run_elab|run_meta|eval|reduceBool|ofReduceBool|debug'
status=0
grep -n -w -E "$words" ./*.lean > scan.txt || status=$?
if [ "$status" -eq 0 ]; then
    echo 'forbidden token found:' >&2
    cat scan.txt >&2
    exit 1
elif [ "$status" -ne 1 ]; then
    echo 'the token scan failed' >&2
    exit 1
fi
status=0
grep -n -F '@[' ./*.lean > scan.txt || status=$?
if [ "$status" -eq 0 ]; then
    echo 'attribute found:' >&2
    cat scan.txt >&2
    exit 1
elif [ "$status" -ne 1 ]; then
    echo 'the attribute scan failed' >&2
    exit 1
fi
echo 'scan: no forbidden tokens in the 22 files'

# 3. Compile.  On failure, show Lean's messages and stop.
flags='-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'
export LEAN_PATH="$build"
fail() {
    cat output.txt >&2
    echo "compilation of $1 failed" >&2
    exit 1
}
: > output.txt
for module in $modules; do
    # shellcheck disable=SC2086
    lean $flags -o "$module.olean" "$module.lean" >> output.txt || fail "$module.lean"
done
# shellcheck disable=SC2086
lean $flags Audit.lean >> output.txt || fail Audit.lean
echo 'build: 22 files compiled'

# 4. Axioms.
expected=$(cat ./*.lean | awk '/^#print axioms / { n++ } END { print n + 0 }')
awk -v expected="$expected" '
    BEGIN { ok["propext"] = 1; ok["Classical.choice"] = 1; ok["Quot.sound"] = 1 }
    function name(line,  s, q) {
        q = sprintf("%c", 39)
        s = substr(line, index(line, q) + 1)
        return substr(s, 1, index(s, q) - 1)
    }
    / does not depend on any axioms$/ { none++; decl[name($0)] = 1; free[name($0)] = 1; next }
    / depends on axioms: \[.*\]$/ {
        s = $0
        sub(/.* depends on axioms: \[/, "", s)
        sub(/\]$/, "", s)
        m = split(s, ax, ", ")
        for (i = 1; i <= m; i++)
            if (!(ax[i] in ok)) { print "unexpected axiom: " $0; bad++ }
        std++
        decl[name($0)] = 1
        next
    }
    { print "unexpected output: " $0; bad++ }
    END {
        if (none + std != expected) {
            printf "expected %d axiom reports, found %d\n", expected, none + std
            bad++
        }
        for (d in decl) { ndecl++; if (d in free) nfree++ }
        printf "axioms: %d reports for %d declarations; %d declarations without axioms, the others with propext, Classical.choice, Quot.sound or a subset\n", none + std, ndecl, nfree
        exit (bad > 0 ? 1 : 0)
    }' output.txt
cat output.txt
echo 'verify_audit.sh: all checks passed'
