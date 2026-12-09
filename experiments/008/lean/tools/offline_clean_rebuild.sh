#!/bin/sh
# Re-verification in a fresh directory, for someone who already has a checkout of
# google-deepmind/formal-conjectures with its dependencies fetched (lake exe cache get), so that
# Mathlib and its prebuilt .olean cache need not be downloaded again.
#
#   tools/offline_clean_rebuild.sh /path/to/formal-conjectures /path/to/new-directory [MIRROR]
#
# MIRROR is a URL or a local clone of https://github.com/riccardobrasca/statements_12_07
# (default: the URL).  The script creates a fresh copy of this package in the new directory and
# takes
#   * the announced statements from MIRROR at the pinned commit (git clone + checkout, so that
#     uncommitted modifications cannot leak in),
#   * formal-conjectures from the git object store of the existing checkout at the pinned commit,
#   * the other dependency checkouts (Mathlib, Batteries, ...; including Mathlib's prebuilt .olean
#     files) from that checkout's .lake/packages, after verifying that each one is at the revision
#     pinned in lake-manifest.json and has a clean working tree.
# No build product of this package or of the statements package is reused: both are compiled from
# source.  Mathlib and its dependencies are NOT recompiled: their .olean files are the ones of the
# existing checkout (downloaded there by `lake exe cache get`).  The declarations of these files
# that the package depends on are re-checked by the kernel in tools/ConeReplay.lean.
set -eu
FC=$(cd "$1" && pwd)
DEST="$2"
MIRROR="${3:-https://github.com/riccardobrasca/statements_12_07}"
HERE=$(cd "$(dirname "$0")/.." && pwd)
PIN_FC=599cfdfc8758de33186b134b3da34563305b7e9c
PIN_ST=cf33598912f22fb27710f3dc09dba2623aa1c0af
if [ -e "$DEST" ]; then echo "destination $DEST already exists"; exit 1; fi
mkdir -p "$DEST/.lake/packages" "$DEST/CrossDist" "$DEST/tools"
cp "$HERE/lean-toolchain" "$HERE/lakefile.toml" "$HERE/lake-manifest.json" "$HERE/CrossDist.lean" \
   "$HERE/verify.sh" "$DEST/"
cp "$HERE"/CrossDist/*.lean "$DEST/CrossDist/"
cp "$HERE"/tools/*.py "$HERE"/tools/*.lean "$HERE"/tools/*.sh "$DEST/tools/"

echo "== announced statements from the mirror at the pinned commit =="
git clone -q "$MIRROR" "$DEST/.lake/packages/statements_12_07"
git -C "$DEST/.lake/packages/statements_12_07" checkout -q --detach "$PIN_ST"
test "$(git -C "$DEST/.lake/packages/statements_12_07" rev-parse HEAD)" = "$PIN_ST"
test -z "$(git -C "$DEST/.lake/packages/statements_12_07" status --porcelain)"
echo "statements_12_07 at $PIN_ST, clean"

echo "== formal-conjectures from the git object store of the existing checkout =="
git clone -q "$FC" "$DEST/.lake/packages/formal_conjectures"
git -C "$DEST/.lake/packages/formal_conjectures" checkout -q --detach "$PIN_FC"
test "$(git -C "$DEST/.lake/packages/formal_conjectures" rev-parse HEAD)" = "$PIN_FC"
test -z "$(git -C "$DEST/.lake/packages/formal_conjectures" status --porcelain)"
echo "formal_conjectures at $PIN_FC, clean"

echo "== dependency checkouts (revision and cleanliness verified) =="
for p in "$FC"/.lake/packages/*; do
  name=$(basename "$p")
  want=$(python3 -c "import json,sys; m=json.load(open(sys.argv[1])); print([q['rev'] for q in m['packages'] if q['name']==sys.argv[2]][0])" "$DEST/lake-manifest.json" "$name")
  have=$(git -C "$p" rev-parse HEAD)
  if [ "$want" != "$have" ]; then echo "$name: revision mismatch ($have, pinned $want)"; exit 1; fi
  if [ -n "$(git -C "$p" status --porcelain)" ]; then echo "$name: working tree not clean"; exit 1; fi
  cp -cRp "$p" "$DEST/.lake/packages/$name" 2>/dev/null || cp -Rp "$p" "$DEST/.lake/packages/$name"
  echo "$name $have clean"
done

cd "$DEST"
SKIP_CACHE=1 ./verify.sh
