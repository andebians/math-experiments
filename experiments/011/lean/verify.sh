#!/bin/sh
# Run from this directory with lake env sh verify.sh.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
set -- MarkerRigidity PrimeMarkers RowCount PowerIncidence DiagonalReduction MarkerColumns Lines AffineIso Twists Abundance OrbitCounts GraphCount QuotientCount ClassProduct FreeCount PowerOrbits Primary RecoverColors Reconstruction Fibres Realize Orient MatchAxes Signatures SignatureCount ProfileProduct MarkerFibres WholeCount FreeMatch GradedMatch OnePower WitnessPair Secants Names LeftProfiles LeftCount RightProfiles RightCount LineSizes ClosedCount Histogram AxisMass Pencil Degrees DegreeFormula Individual LogFactorial LogJ LogPack LogXY Expansion Growth
for m do
  echo "Checking $m"
  src=.
  if [ ! -f "$m.lean" ]; then src=../../014/lean; fi
  (cd "$src" && lean -o "$out/$m.olean" "$m.lean")
done
leanchecker -v "$@"
python3 check_witnesses.py
python3 check_asymptotic.py
