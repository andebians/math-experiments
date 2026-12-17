#!/bin/sh
# From experiments/011/lean run lake env sh ../../011-014/verify.sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
set -- $(awk '/^import /{print $2}' Joint.lean) Joint
for m do
  echo "Checking $m"
  case "$m" in
    Joint) src=. ;;
    *) if [ -f "../014/lean/$m.lean" ]; then src=../014/lean; else src=../011/lean; fi ;;
  esac
  (cd "$src" && lean -o "$out/$m.olean" "$m.lean")
done
leanchecker -v "$@"
for i in 011 014; do
  (cd "../$i"
   for t in check_*.py lean/check_*.py; do echo "$i/$t"; python3 -I "$t"; done)
done
if [ "${FRESH:-1}" = 1 ]; then leanchecker --fresh -v Joint; fi
