#!/bin/sh
# Run from this directory with lake env sh verify.sh.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
set -- IntersectionCounts CyclicLayers PowerIncidence DiagonalReduction Primary RecoverColors Reconstruction Fibres TreeTests TreeRecovery Moments Bounded PrimaryTrees Extend Containment Separation Complement TreeSize RankMeet Narrow Breadth Uniform TorsionIso Splitting Gamma LiftTrees SylowParts TwoPowers PowerWidth PowerRank
for m do
  echo "Checking $m"
  src=.
  if [ ! -f "$m.lean" ]; then src=../../011/lean; fi
  (cd "$src" && lean -o "$out/$m.olean" "$m.lean")
done
leanchecker -v "$@"
python3 check_branching.py
python3 check_hierarchy.py
python3 check_sharpness.py
python3 check_binary_paths.py
