#!/bin/sh
# Compare the formal edge list `Bridge.arcs k` with Definitions 3.1 and 3.3.
#
# Run from experiments/009/paper as
#     sh lean/verify_arcs.sh
# With elan, select the toolchain for this run by
#     ELAN_TOOLCHAIN=leanprover/lean4:v4.24.0 sh lean/verify_arcs.sh
#
# The script compiles the 21 modules of ../checkpoint-2026-12-11 in a
# temporary directory, runs lean/ArcsDump.lean, which prints `arcs k` for
# 3 <= k <= 10, and compares the output with checks/compare_arcs.py.
# It needs python3 and leaves nothing behind. The Lean version is checked in
# the temporary directory, where the modules are compiled, so that elan picks
# the same toolchain for the check and for the build.
set -eu

want=4.24.0
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../checkpoint-2026-12-11"
modules='Bridge Recovery Corners Bounds Split Transfer Balance Routes Converse Rational Equivalence Fixed Palette Rows Arcs CheckTerms Decode Filters Smooth Smoke Main'

build=$(mktemp -d "${TMPDIR:-/tmp}/arcs-check.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
for module in $modules; do
    cp "$src/$module.lean" "$build/"
done
cp "$here/ArcsDump.lean" "$build/"
cd "$build"

version=$(lean --version) || { echo 'lean was not found' >&2; exit 1; }
case "$version" in
    *"version $want,"*) ;;
    *) echo "this script needs Lean $want" >&2; exit 1 ;;
esac
export LEAN_PATH="$build"
for module in $modules; do
    lean -o "$module.olean" "$module.lean" > output.txt || {
        cat output.txt >&2
        echo "compilation of $module.lean failed" >&2
        exit 1
    }
done
lean ArcsDump.lean > arcs.txt || {
    cat arcs.txt >&2
    echo 'ArcsDump.lean failed' >&2
    exit 1
}
python3 -I -B "$here/../checks/compare_arcs.py" arcs.txt
