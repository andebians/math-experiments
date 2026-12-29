#!/bin/sh
# Runs the complete deterministic verification suite for Experiment 016:
#   1. All exact Python mathematical verification scripts (`checks/verify_*.py`)
#   2. Claim, bibliography, PDF, and Lean-hygiene audit (`tools/audit_claims.py`)
#   3. Automated 12-mutant fault-injection suite (`tools/mutate_checks.py`)
#   4. Optional Lean 4.34.1 kernel build + replay when `RUN_LEAN=1` (`tools/verify_lean.sh`)
set -eu
cd "$(dirname "$0")"

for c in \
  checks/verify_1_sperner.py \
  checks/verify_2_flag_complex.py \
  checks/verify_3_star_and_controls.py \
  tools/audit_claims.py \
  tools/mutate_checks.py
do
  echo "== python3 -I -B $c"
  python3 -I -B "$c"
done

if [ "${RUN_LEAN:-0}" = 1 ]; then
  echo "== tools/verify_lean.sh"
  sh tools/verify_lean.sh
fi

echo "== all steps succeeded"
