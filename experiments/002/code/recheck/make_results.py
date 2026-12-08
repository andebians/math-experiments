#!/usr/bin/env python3
"""
make_results.py -- runs every check script and writes RESULTS.md containing the
exact command lines and their raw, unedited outputs (stdout+stderr).
"""
import os
import platform
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
COMMANDS = [
    "python3 test_tools.py",
    "python3 claims_1_2_5.py",
    "python3 claim3_real_minimality.py",
    "python3 claim3_attacks.py 200",
    "python3 claim6_member.py 3000",
    "python3 family_survey.py 200000",
    "python3 claim7_published.py",
    "python3 claim8_lifting.py 30000 20000 12000",
    "python3 heuristic_density.py",
]

SUMMARY = """
## Summary of verdicts (details and raw outputs below)

| Claim | Verdict | How |
|---|---|---|
| 1 tie identity | CONFIRMED rigorously | exact expansion of both degree-6 forms in Z[s,u]; difference is the zero polynomial |
| 2 positivity / distinctness | CONFIRMED rigorously | the 9 forms and their 36 differences are linear in t=u/s; exact signs at t=-494/100 and t=96/100 |
| 3 global minimality on the real cone | CONFIRMED rigorously | all 3^9 maps (3281 partitions); positivity of 3279 integer polynomials on [-494/100, 96/100] proved twice (Sturm root count = 0; all Bernstein coefficients > 0); unbalanced maps handled via s >= 1 |
| 4 integer theorem | CONFIRMED rigorously (logic) | follows from 1-3 + unique factorisation; additionally brute-forced on all 2219 members with s <= 200000 |
| 5 local conditions | CONFIRMED rigorously | determinants, gcds, explicit residues for p = 2,3,5,7, counting argument (p-1)(p-8) > 0 for p >= 11 |
| 6 smallest member (282,-275) | CONFIRMED rigorously | exact primality, exact enumeration of all 3281 boxes of n, two independent scans of s <= 320, exact bound: s >= 295 gives larger volume |
| 7 published examples | CONFIRMED rigorously | exact enumeration over all divisor triples |
| 8 lifting lemma | CONFIRMED rigorously | proof checked line by line (valid; hypothesis even stronger than needed) + exhaustive test, 0 counterexamples |

No claim was refuted.  Remarks / imprecisions found (none invalidates a claim):

1. R = K as multisets on the ray 3u = -8s, which lies INSIDE the cone (there L11*L13 = L22*L32).
   So "R != K" does not follow from Claims 1-3; it needs unique factorisation (primality + distinctness),
   which also shows that no family member lies on that ray.
2. The cone is not maximal: with s >= 1 Claim 3 holds exactly for 274 - sqrt(77809) < u/s < 53/55
   (about -4.942646 < u/s < 0.963636).  First ties: R with L13<->L21 swapped (left, irrational ratio),
   K with L22<->L33 swapped (right, RATIONAL ratio 53/55: integer points (55j,53j) carry a triple tie,
   but can never have nine prime values).  Beyond the tie rays the theorem's conclusion fails at every
   prime point found (299 points with s <= 200000: unique minimal box, neither R nor K).
3. The hypothesis s >= 1 of the real version is needed (an unbalanced map beats R at s = 7/50, t = 24/25),
   but it has slack: the argument works for all s >= 2/5.
4. Lifting lemma: the proof only uses T^k > n/m for divisors m >= 2, i.e. T^k > n/p_min(n) suffices;
   T^k > n is stronger than needed (failures observed only for T^k < 0.49 n).
5. Smallest member: every cone point with s >= 295 has larger volume than n(282,-275), so a search of
   s <= 294 suffices; s <= 320 is enough.
"""


def main():
    out = []
    out.append("# Independent recheck -- raw results\n")
    out.append("All scripts were written from scratch for this audit (Python 3 standard library only).\n")
    out.append("Everything that is used as a proof is exact integer / `fractions.Fraction` arithmetic;\n"
               "floating point appears only in clearly labelled display/exploration lines.\n")
    out.append("- working directory: `%s`\n- python: `%s`\n- platform: `%s`, %d CPUs\n- date: %s\n"
               % (os.path.basename(HERE), sys.version.split()[0], platform.platform(), os.cpu_count(),
                  time.strftime("%Y-%m-%d %H:%M:%S")))
    out.append("\nFiles: `common.py` (exact polynomial tools: Sturm, Bernstein, root isolation; forms; partitions), "
               "`boxes.py` (generic k-box enumeration), `test_tools.py`, `claims_1_2_5.py`, "
               "`claim3_real_minimality.py`, `claim3_attacks.py`, `claim6_member.py`, `family_survey.py`, "
               "`claim7_published.py`, `claim8_lifting.py`, `heuristic_density.py` (float exploration only), "
               "`make_results.py`.\n")
    out.append(SUMMARY)
    out.append("\n# Exact commands and raw outputs\n")
    total = 0.0
    for cmd in COMMANDS:
        t0 = time.time()
        proc = subprocess.run(cmd, shell=True, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        dt = time.time() - t0
        total += dt
        print("%-45s exit %d  %.1f s" % (cmd, proc.returncode, dt))
        out.append("\n## `%s`\n" % cmd)
        out.append("(run in `%s`; exit status %d; wall time %.1f s)\n" % (os.path.basename(HERE), proc.returncode, dt))
        out.append("\n```text\n" + proc.stdout.rstrip("\n") + "\n```\n")
    out.append("\nTotal wall time of all commands: %.1f s\n" % total)
    with open(os.path.join(HERE, "RESULTS.md"), "w") as f:
        f.write("".join(out))
    print("RESULTS.md written (%.1f s total)" % total)


if __name__ == "__main__":
    main()
