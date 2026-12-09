#!/bin/sh
# Offline re-verification in a fresh directory, for someone who already has a checkout of
# google-deepmind/formal-conjectures with its dependencies fetched (lake exe cache get).
#
#   tools/offline_clean_rebuild.sh /path/to/formal-conjectures /path/to/new-directory
#
# The script creates the new directory (the path must not exist yet), puts a fresh copy of this
# package into it and takes
#   * the upstream sources from the GIT OBJECT STORE of the existing checkout at the pinned commit
#     (git clone + checkout; uncommitted modifications of that checkout cannot leak in), and
#   * the dependency checkouts (Mathlib, Batteries, ... including Mathlib's prebuilt .olean cache)
#     from that checkout's .lake/packages, after verifying that each one is at the revision pinned
#     in lake-manifest.json and has a clean working tree.
# No build product of formal-conjectures or of this package is reused: both are compiled from
# source.  Mathlib and its dependencies are NOT recompiled (their cached .olean files are reused).
set -eu
FC=$(cd "$1" && pwd)
DEST="$2"
HERE=$(cd "$(dirname "$0")/.." && pwd)
PIN=599cfdfc8758de33186b134b3da34563305b7e9c
if [ -e "$DEST" ]; then echo "destination $DEST already exists"; exit 1; fi
mkdir -p "$DEST/.lake/packages" "$DEST/BoxFamily" "$DEST/tools"
cp "$HERE/lean-toolchain" "$HERE/lakefile.toml" "$HERE/lake-manifest.json" "$HERE/BoxFamily.lean" \
   "$HERE/verify.sh" "$DEST/"
cp "$HERE"/BoxFamily/*.lean "$DEST/BoxFamily/"
cp "$HERE"/tools/*.py "$DEST/tools/"

echo "== upstream sources from the git object store of $FC =="
git clone -q "$FC" "$DEST/.lake/packages/formal_conjectures"
git -C "$DEST/.lake/packages/formal_conjectures" checkout -q --detach "$PIN"
test "$(git -C "$DEST/.lake/packages/formal_conjectures" rev-parse HEAD)" = "$PIN"
test -z "$(git -C "$DEST/.lake/packages/formal_conjectures" status --porcelain)"
echo "formal_conjectures at $PIN, clean"

echo "== dependency checkouts (revision and cleanliness verified) =="
for p in "$FC"/.lake/packages/*; do
  name=$(basename "$p")
  want=$(python3 -I -c "import json,sys; m=json.load(open(sys.argv[1])); print([q['rev'] for q in m['packages'] if q['name']==sys.argv[2]][0])" "$DEST/lake-manifest.json" "$name")
  have=$(git -C "$p" rev-parse HEAD)
  if [ "$want" != "$have" ]; then echo "$name: revision mismatch ($have, pinned $want)"; exit 1; fi
  if [ -n "$(git -C "$p" status --porcelain)" ]; then echo "$name: working tree not clean"; exit 1; fi
  cp -cRp "$p" "$DEST/.lake/packages/$name" 2>/dev/null || cp -Rp "$p" "$DEST/.lake/packages/$name"
  echo "$name $have clean"
done

cd "$DEST"
SKIP_CACHE=1 ./verify.sh
