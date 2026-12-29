#!/usr/bin/env python3
r"""
mutate_checks.py — Automated mutation / fault-injection test suite for Experiment 016,
modeled on Anthropic's `crypto-notes/tools/mutate` discipline.

Plants 12 targeted mathematical and algorithmic faults into temporary copies of
`checks/verify_1_sperner.py`, `checks/verify_2_flag_complex.py`, and
`checks/verify_3_star_and_controls.py` and asserts that EVERY single mutant is
killed (returns non-zero exit status).
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent


MUTATIONS: list[tuple[str, str, str, str]] = [
    # --- Mutants for checks/verify_1_sperner.py ---
    (
        "M01_wrong_sperner_layer",
        "checks/verify_1_sperner.py",
        "r = (k + 1) // 2",
        "r = k",
    ),
    (
        "M02_off_by_one_sperner_capacity",
        "checks/verify_1_sperner.py",
        "limit = comb(k, k // 2)",
        "limit = comb(k, k // 2) - 1",
    ),
    (
        "M03_drop_height_exponent_in_unit_shift",
        "checks/verify_1_sperner.py",
        "tx = G.pow(x, pow(w, ht))",
        "tx = G.pow(x, w)",
    ),
    (
        "M04_invert_negative_control_order_check",
        "checks/verify_1_sperner.py",
        "assert Counter(D30.orders) != Counter(C5_x_S3.orders)",
        "assert Counter(D30.orders) == Counter(C5_x_S3.orders)",
    ),
    # --- Mutants for checks/verify_2_flag_complex.py ---
    (
        "M05_flip_sperner_covering_threshold",
        "checks/verify_2_flag_complex.py",
        "(2, 2, False), (2, 3, True)",
        "(2, 2, True), (2, 3, True)",
    ),
    (
        "M06_drop_third_cyclic_implication_monoid",
        "checks/verify_2_flag_complex.py",
        "assert ({s, t} <= M12) or ({s, t} <= M23) or ({s, t} <= M31)",
        "assert ({s, t} <= M12) or ({s, t} <= M23)",
    ),
    (
        "M07_break_holonomy_fiber_witness",
        "checks/verify_2_flag_complex.py",
        "idx_Y[(k ^ 1, a, -1, 0, k, c)]",
        "idx_Y[(k, a, -1, 0, k, c)]",
    ),
    (
        "M08_collapse_parity_deck_4cycle_gadget",
        "checks/verify_2_flag_complex.py",
        "gadget = E_bit1 if s[p_idx] == 1 else E_bit0",
        "gadget = E_bit0",
    ),
    # --- Mutants for checks/verify_3_star_and_controls.py ---
    (
        "M09_replace_primitive_root_by_one",
        "checks/verify_3_star_and_controls.py",
        "if all(pow(g, phi // q, p) != 1 for q in factors):",
        "if True:",
    ),
    (
        "M10_wrong_hub_iteration_count",
        "checks/verify_3_star_and_controls.py",
        "x_hub = iterate_map(P_t, z, p_hub - 1)",
        "x_hub = iterate_map(P_t, z, p_hub - 2)",
    ),
    (
        "M11_corrupt_icosahedral_golden_ratio",
        "checks/verify_3_star_and_controls.py",
        "\n    u = (1, 8, 7)\n",
        "\n    u = (1, 5, 7)\n",
    ),
    (
        "M12_invert_conformal_fiber_separation",
        "checks/verify_3_star_and_controls.py",
        "assert fib2_G != fib2_H",
        "assert fib2_G == fib2_H",
    ),
]


def run_mutation_suite() -> None:
    killed = 0
    survived = []

    with tempfile.TemporaryDirectory(prefix="exp016_mut_") as tmpdir:
        tmp_path = Path(tmpdir)
        for mut_id, rel_file, target, replacement in MUTATIONS:
            src_path = REPO_ROOT / rel_file
            src_text = src_path.read_text(encoding="utf-8")
            count = src_text.count(target)
            if count != 1:
                raise RuntimeError(
                    f"Mutation {mut_id} target matched {count} times (expected 1) in {rel_file}"
                )
            mutated_text = src_text.replace(target, replacement, 1)
            mut_file = tmp_path / f"{mut_id}_{src_path.name}"
            mut_file.write_text(mutated_text, encoding="utf-8")

            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(mut_file)],
                cwd=str(REPO_ROOT),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                timeout=45,
                env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")},
            )
            if proc.returncode != 0:
                killed += 1
                print(f"[KILLED] {mut_id} ({rel_file}) -> exit {proc.returncode}")
            else:
                survived.append(mut_id)
                print(f"[SURVIVED!] {mut_id} ({rel_file}) unexpectedly exited 0!")

    if survived:
        raise AssertionError(f"Mutation testing failed! Surviving mutants: {survived}")

    print(f"mutate_checks.py: ALL {killed}/{len(MUTATIONS)} MUTANTS KILLED (100% mutation score).")


if __name__ == "__main__":
    run_mutation_suite()
