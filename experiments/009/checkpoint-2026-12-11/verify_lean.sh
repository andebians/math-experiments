#!/bin/sh
# Run with sh verify_lean.sh from the checkpoint directory. Lean 4.24.0, Std.
set -eu
lean --version
modules='Bridge Recovery Corners Bounds Split Transfer Balance Routes Converse Rational Equivalence Fixed Palette Rows Arcs CheckTerms Decode Filters Smooth Smoke Main'
build=$(mktemp -d ./lean-check.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
for module in $modules; do
    cp "$module.lean" "$build/"
done
(
    cd "$build"
    export LEAN_PATH=.
    for module in $modules; do
        printf '%s\n' "$module"
        lean -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
)
