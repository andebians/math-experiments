#!/bin/sh
# Offline re-verification in a fresh directory, for someone who already has a checkout of
# google-deepmind/formal-conjectures (or any other project) whose .lake/packages contains Mathlib
# at the pinned revision together with its prebuilt .olean cache (lake exe cache get).
#
#   tools/offline_clean_rebuild.sh /path/to/formal-conjectures /path/to/new-empty-directory
#
# The script creates a fresh copy of this package (sources and tools only, no build products) in
# the new directory and takes the dependency checkouts (Mathlib, Batteries, ... including
# Mathlib's prebuilt .olean cache) from that checkout's .lake/packages, after verifying that each
# one is at the revision pinned in lake-manifest.json and has a clean working tree.
# No build product of this package is reused: all its modules are compiled from source.
# Mathlib and its dependencies are NOT recompiled (their cached .olean files are reused).
set -eu
FC=$(cd "$1" && pwd)
DEST="$2"
HERE=$(cd "$(dirname "$0")/.." && pwd)
if [ -e "$DEST" ]; then echo "destination $DEST already exists"; exit 1; fi
mkdir -p "$DEST/.lake/packages" "$DEST/PowerMaps" "$DEST/tools" "$DEST/logs"
DEST=$(cd "$DEST" && pwd)
cp "$HERE/lean-toolchain" "$HERE/lakefile.toml" "$HERE/lake-manifest.json" "$HERE/PowerMaps.lean" \
   "$HERE/verify.sh" "$DEST/"
cp "$HERE"/PowerMaps/*.lean "$DEST/PowerMaps/"
cp "$HERE"/tools/*.py "$HERE"/tools/*.lean "$HERE"/tools/*.sh "$DEST/tools/"

echo "== dependency checkouts (revision and cleanliness verified) =="
for p in "$FC"/.lake/packages/*; do
  name=$(basename "$p")
  want=$(python3 -c "import json,sys; m=json.load(open(sys.argv[1])); r=[q['rev'] for q in m['packages'] if q['name']==sys.argv[2]]; print(r[0] if r else 'NOT-NEEDED')" "$DEST/lake-manifest.json" "$name")
  if [ "$want" = "NOT-NEEDED" ]; then echo "$name: not a dependency of this package, skipped"; continue; fi
  have=$(git -C "$p" rev-parse HEAD)
  if [ "$want" != "$have" ]; then echo "$name: revision mismatch ($have, pinned $want)"; exit 1; fi
  if [ -n "$(git -C "$p" status --porcelain)" ]; then echo "$name: working tree not clean"; exit 1; fi
  cp -cRp "$p" "$DEST/.lake/packages/$name" 2>/dev/null || cp -Rp "$p" "$DEST/.lake/packages/$name"
  echo "$name $have clean"
done

cd "$DEST"
CODE_DIR=${CODE_DIR:-"$HERE/../code"} UPSTREAM_DEFS=${UPSTREAM_DEFS:-"$HERE/../src/formal-papers/Defs.lean"} \
  SKIP_CACHE=1 ./verify.sh
