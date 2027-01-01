#!/bin/sh
# Runs the programs listed in certxiv.json. With RUN_LEAN=1 also the Lean build, the axiom check
# and the kernel replay (tools/verify_lean.sh).
set -eu
cd "$(dirname "$0")"
for c in checks/verify_1_lines_and_circles.py checks/verify_2_moebius_graphs.py tools/audit_claims.py
do
  echo "== python3 -I -B $c"
  python3 -I -B "$c"
done
if [ "${RUN_LEAN:-0}" = 1 ]; then
  echo "== tools/verify_lean.sh"
  sh tools/verify_lean.sh
fi
echo "== all steps succeeded"
