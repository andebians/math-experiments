#!/usr/bin/env bash
# Writes the transcripts in logs/ (see logs/README.md):
#   01_environment.txt   date, system, toolchain, the SHA-256 of every input file, and the digest
#                        of that list at the start and at the end of the run
#   02_lake_build.txt    lake build of the package after removing its build directory (Mathlib and
#                        the other dependencies are not rebuilt)
#   03_axioms.txt        lean DistanceFields/Audit.lean: #print axioms and #check of the main
#                        statements
#   04_leanchecker.txt   leanchecker on the thirty modules of the package
#   05_python_checks.txt the five checks listed in certxiv.json
#   06_all_theorems.txt  the axioms behind every theorem of the package (tools/AllAxioms.lean)
# Every transcript starts with its command; the next line records the digest of the input files
# (the SHA-256 of the list of their checksums in 01_environment.txt).
# Usage: tools/replay.sh, in a clone where `lake exe cache get` has been run.  Needs elan and
# python3.  Exit status 0 only if every step succeeded and no input file changed during the run.
set -u
cd "$(dirname "$0")/.." || exit 2
REPO="$(pwd -P)"
LOGS="$REPO/logs"
# leanchecker replays modules in parallel and each one loads Mathlib: limit the memory it needs.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
mkdir -p "$LOGS"
FAILED=0

sanitize() {
  # no absolute paths of this machine in the transcripts (on macOS /tmp is /private/tmp)
  sed -e "s#$REPO#<repo>#g" -e "s#${REPO#/private}#<repo>#g" -e "s#$HOME#~#g"
}

# The input files: what git lists (tracked, or untracked and not ignored), without logs/, Markdown
# files, and hidden files and directories other than .gitignore.
INPUTS_PY='
import hashlib, sys
block = ""
for name in sys.stdin.read().split("\n"):
    if not name or name.startswith("logs/") or name.endswith(".md"):
        continue
    if any(part.startswith(".") and part != ".gitignore" for part in name.split("/")):
        continue
    with open(name, "rb") as fh:
        block += "%s  %s\n" % (hashlib.sha256(fh.read()).hexdigest(), name)
if sys.argv[1] == "list":
    sys.stdout.write(block)
else:
    print(hashlib.sha256(block.encode("utf-8")).hexdigest())
'
inputs() {
  git ls-files --cached --others --exclude-standard | LC_ALL=C sort | python3 -I -c "$INPUTS_PY" "$1"
}

step() {
  # step LOGFILE COMMAND...: run COMMAND, record command, input digest, output, exit status, time
  local name="$1"
  shift
  local log="$LOGS/$name" tmp
  tmp="$(mktemp)"
  printf '$ %s\ninputs: %s\n' "$*" "$DIGEST" > "$log"
  local t0 t1 status
  t0=$(date +%s)
  "$@" > "$tmp" 2>&1
  status=$?
  t1=$(date +%s)
  sanitize < "$tmp" >> "$log"
  rm -f "$tmp"
  printf 'exit status: %s\nwall time: %s s\n' "$status" "$((t1 - t0))" >> "$log"
  printf '%-24s exit status %s, %s s\n' "$name" "$status" "$((t1 - t0))"
  return "$status"
}

DIGEST="$(inputs digest)"
{
  echo "date (UTC): $(date -u '+%Y-%m-%d %H:%M:%S')"
  echo "system: $(uname -srm)"
  echo "elan: $(elan --version 2>&1 | head -1)"
  echo "lean-toolchain: $(cat lean-toolchain)"
  echo "lean: $(lake env lean --version 2>&1 | head -1)"
  echo "lake: $(lake --version 2>&1 | head -1)"
  echo "python3: $(python3 --version 2>&1)"
  echo "git: parent commit $(git rev-parse HEAD 2>/dev/null)"
  echo
  echo "inputs: $DIGEST (SHA-256 of the list below)"
  echo
  echo "SHA-256 of the input files (git ls-files --cached --others --exclude-standard,"
  echo "without logs/, *.md, and hidden files and directories other than .gitignore):"
  inputs list
} 2>&1 | sanitize > "$LOGS/01_environment.txt"
echo "01_environment.txt       written"

rm -rf "$REPO/.lake/build"
step 02_lake_build.txt lake build || FAILED=1
# The remaining Lean steps only read the build and run at the same time.
step 03_axioms.txt lake env lean DistanceFields/Audit.lean &
PID3=$!
step 04_leanchecker.txt lake env leanchecker -v DistanceFields &
PID4=$!
step 06_all_theorems.txt lake env lean tools/AllAxioms.lean &
PID6=$!

{
  for c in checks/verify_1_hexagons.py checks/verify_2_sharp.py checks/verify_3_fields.py checks/verify_4_cubic.py checks/verify_5_planar.py; do
    echo "\$ python3 -I $c"
    echo "inputs: $DIGEST"
    t0=$(date +%s)
    python3 -I "$c"
    status=$?
    t1=$(date +%s)
    echo "exit status: $status"
    echo "wall time: $((t1 - t0)) s"
    echo
    if [ "$status" -ne 0 ]; then echo "FAILED: $c"; fi
  done
} 2>&1 | sanitize > "$LOGS/05_python_checks.txt"
if grep -q '^FAILED: ' "$LOGS/05_python_checks.txt"; then FAILED=1; fi
echo "05_python_checks.txt     $(grep -c '^exit status: 0$' "$LOGS/05_python_checks.txt") of 5 checks with exit status 0"

for pid in "$PID3" "$PID4" "$PID6"; do
  wait "$pid" || FAILED=1
done

# The prefix DistanceFields must have covered every module of the package.
expected="$(printf '%s\n' DistanceFields.lean DistanceFields/*.lean | sed 's|/|.|g;s|\.lean$||' | LC_ALL=C sort)"
actual="$(awk '/^replaying /{print $2}' "$LOGS/04_leanchecker.txt" | LC_ALL=C sort)"
if [ "$actual" != "$expected" ]; then
  echo "== kernel replay module inventory mismatch =="
  FAILED=1
fi

END_DIGEST="$(inputs digest)"
echo "inputs at the end of the run: $END_DIGEST" >> "$LOGS/01_environment.txt"
if [ "$END_DIGEST" != "$DIGEST" ]; then
  echo "== an input file changed during the run =="
  FAILED=1
fi
if [ "$FAILED" -ne 0 ]; then
  echo "== some step failed =="
  exit 1
fi
echo "== all steps succeeded =="
