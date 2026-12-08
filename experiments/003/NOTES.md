# Minimum net-saturated graphs at orders 8 and 10 — research report

## Status
**Rediscovery (independent confirmation).** The classification |SAT(8,net)| = 10 and |SAT(10,net)| = 8, with identical canonical graph6 lists, was posted on 2026-12-01 in
https://github.com/the-omega-institute/trureturing/issues/37552, with a claimed Lean kernel check of both orders.
Our computation (2026-12-07) was made without knowledge of it. Found during the novelty audit of 2026-12-08.

- **Verified (by us, two independent filters plus brute-force certificates):** the classification above, and sat(8) = 12, sat(10) = 15.
- **Possibly new, minor:** the Wagner graph and the Petersen graph are among the extremal graphs. Lemma: a triangle-free graph with diameter 2 and min degree ≥ 3 is net-saturated. The issue does not name these graphs, and no literature statement was found.
- **Unresolved:** a human-readable proof of the full n = 8 and n = 10 classification. Cao–Wang's Section 3 restricts the cases, but completing it by hand was not attempted.

Gap source: Cao–Wang arXiv:2611.02399, which states "a complete classification at orders eight and ten is not asserted here". Edge minimum: Zhao–You–Zhang arXiv:2605.07179, Thm 1.5.

## Verification checklist (verify.py, 2.6 s)
- Containment is ordinary, not induced. `netsat.c` `hasnet` and `verify.py` (`NET`) require only the 6 net adjacencies.
- Completeness: geng (nauty 2.9.3) layer counts for e = 0..12 (n = 8, 3,793 graphs) and e = 0..15 (n = 10, 269,522 graphs) equal the Burnside counts computed in verify.py.
- Survivors exist only at e = 3n/2, which independently confirms the saturation number at n = 8 and 10.
- Second filter (crosscheck.py, networkx monomorphism) on the full top layers gives 10 and 8.
- Pairwise non-isomorphism checked (VF2). Canonical forms: satcanon8.g6 and satcanon10.g6 (labelg).
- Net-freeness of each graph by brute force over injective 6-tuples. A net witness for every non-edge is in certificates.json. Adjacency lists are in adjacency_lists.txt.
- Controls: n = 12 gives 4 (Cao–Wang Thm 1.1). n = 7, 9, 11 give 1 each (ZYZ).
- Triangle-free cubic graphs of diameter 2 are unique at n = 6, 8, 10 (K33, Wagner, Petersen), checked with geng.

## Files
netsat.c, crosscheck.py, families.py, verify.py, certificates.json, adjacency_lists.txt, sat_n*_e*.g6, log_n*_e*.txt
note.tex / note.pdf: research note (compiled with Tectonic 0.17.0).

## Reproduce
    cc -O2 -o netsat netsat.c
    for e in $(seq 0 15); do geng -q 10 $e:$e | ./netsat > sat_n10_e$e.g6 2> log_n10_e$e.txt; done   # similarly n=8, e<=12
    python verify.py; python crosscheck.py all_n10_e15.g6 all

## Provenance
- Model: Claude Opus 5.5 (claude-opus-5-5) in Claude Code. The human researcher set the priorities and verification requirements.
- Toolchain: nauty 2.9.3 (Homebrew), Apple clang 21.0.0, Python 3.15.2, networkx 3.7.
- Compute: under 5 CPU-minutes in total.
- SHA-256 hashes: netsat.c 3a3705398c19…, verify.py ec6a7da3f875…, satcanon8.g6 bcccd0f16d8e…, satcanon10.g6 6a334308679a….
