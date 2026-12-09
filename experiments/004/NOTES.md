# Research notes, revision 2 (8–9 December 2026)

The notes of revision 1 follow below the line, unchanged. Statements and proofs are in `note.pdf`; this file records how revision 2 was obtained, what was computed, and how to reproduce it.

## What revision 1 left open

Revision 1 ended with: "Unresolved: a conceptual explanation of the 288 pair, and whether a single structural reason underlies all five examples", and with a minimality statement that depended on two theorems of the source paper and on nauty certificates. Revision 2 addresses both.

## Course of the work

1. **Structure of the pair of order 288.** Both groups are (C3 × C3) ⋊ Q with Q of order 32 acting through two characters s1, s2 with values ±1. Writing Q as (C4 × C2 × C2) ⋊ C2 with coordinates (i, j1, j2, e), the squares of all 32 elements can be listed by hand (Lemma 9 of the note). The two groups Q differ in one place only: which of the two central involutions z0, z1 is the square of the elements that centralise the first copy of C3 and invert the second.
2. **The family.** Nothing in the argument uses that the normal subgroup is C3 × C3: any B × B with B abelian of odd order works (Theorem 1). Checked by exhaustive computation for B = Z/3, Z/5, Z/7, Z/9 (`code/family_a.py`: exact canonical forms of all Γ_t, the counting invariant, and colour refinement of the power structure) and with explicit bijections for B = Z/3, …, Z/15 (`code/explicit_bijections.py`). The presentation gives SmallGroup(288,610) and SmallGroup(288,621) for B = Z/3 (`code/family_a_ids.g`).
3. **The earlier example of order 4374.** Rebuilt from its description and checked (`code/family_b.py 3 2`). Its mechanism is different: a 3-group P of class 2 with an involution, where the two groups differ in the size of the normaliser of the centraliser of the involution. This generalises to any finite field of odd order and any prime q dividing r − 1 (Theorem 2); checked for (r, q) = (5, 2) and (7, 3). The case (7, 3) has order 2,470,629 and takes about 5 minutes.
4. **What ~2 and ~5 see.** Proposition 6 (criterion for ~2) and Lemma 8 (structure of Γ_t) of the note. In short: ~2 records the commuting relation between elements of coprime prime power orders, ~5 only records, for each element y, the tree of the elements of C(y) whose order is built from the primes of t.
5. **Classes without separating pairs.** Theorem 4. Part (i) was first conjectured from the minimality certificate (the 49 groups of this shape below order 288 never meet two ~2-classes inside an order-multiset class, `code/classA_crosscheck.py`), then proved, then tested by constructing the bijection of the proof for all 2907 presentations ⟨x, y | x^a = y^b = 1, yxy⁻¹ = x^r⟩ with gcd(a, b) = 1 and ab ≤ 400 (`code/zgroups_check.py`; 931 classes of equal order multisets, 1976 bijections, all power-preserving).
6. **Minimality.** New certificate in `minimality/` with its own README. The verifier uses GAP only. It no longer uses the theorem "isomorphic digraphs of cyclic subgroups imply ~2" of the source paper: every ~2-equivalence below order 288 is witnessed by an explicit bijection. The remaining theoretical input (order multisets detect nilpotency; nilpotent groups) is proved in Section 6 of the note.
7. **Lean.** Package in `lean/`: the family of item 2 for B = Z/m, all odd m ≥ 3. The definitions of ~2 and ~5 are those of the Lean formalisation of the source paper (google-deepmind/formal-papers-2026), copied with attribution in `lean/PowerMaps/Defs.lean`.
8. **Two exponents.** For the pairs of order at most 500: `code/two_exponents.py` (colour refinement) and `code/two_exponents_sets.py` (classes of involutions with equal centraliser in the 3-part). Three of the five pairs are separated by the exponents (2, 3); the other two, of order 486, show the same obstruction as the example of order 4374 and are not separated by colour refinement at all.
9. **Searches with negative outcome.** Is there a separating pair with abelian Sylow subgroups? For the groups F_p^n ⋊ C2^k the two relations have explicit descriptions (Proposition 23 of the note). `code/elab_search.py` runs through all multiplicity functions and compares them with these criteria; its test for ~2 was first a plain backtracking search, which did not finish for k = 4, and was replaced by individualisation and refinement (complete; every positive answer is verified on the bijection found). `code/agroup_search.py` is a brute-force search on the groups themselves for various abelian B; its test is one-sided (it can show that two groups are not ~2, not that they are). Neither found a separating pair in the ranges listed in the note and in the logs. These are bounded searches, not theorems.
10. **Isomorphism classes.** While extending the search it turned out that for these groups ~2 is the same as isomorphism, and that the isomorphism classes are the orbits of GL(k,2) on the multiplicity functions (Proposition 24; proof by a matroid argument: a bijection as in Proposition 23(ii) induces a rank-preserving bijection between the two sets of characters, and over F_2 such a bijection is induced by a linear map). `code/elab_orbits.py` therefore enumerates one representative per isomorphism class, level by level, and looks for two classes with the same invariants of Proposition 23(i). It found none among, for example, 329,724 classes for k = 4, p = 3, n ≤ 19. In the ranges searched, ~5 therefore implies isomorphism for these groups. `code/elab_iso_check.py` checks Proposition 24 in small cases by computing the orbits by brute force. The two search programs agree on the number of classes wherever their ranges overlap (compare `logs/elab_search_v2.log` with the logs `elab_orbits_*`).
11. **Prior work, second look.** The referee for prior work found that the first draft of this revision described the earlier work incorrectly: the note with the pair of order 4374 dates from 2 November 2026, it had been formalised in Lean on 19 November, and a search up to order 192 had been reported on 18 September. Several lemmas were found in the literature. The note, the page and the README were corrected; see `AUDIT.md`.
12. **Referee for the mathematics.** No error in a statement; three one-line gaps and several overstatements, listed with the changes in `AUDIT.md`. Two additions came out of it: Theorem 1(b) holds for every odd u divisible by exp B (so squares and cubes suffice for the pair of order 288), checked by `code/family_a_b.py`, also for B = C3 × C3; and `code/zgroups_isotypes.g`, which shows that the test of Theorem 4 over metacyclic presentations compares non-isomorphic groups in four classes only. The referee's own programs are in `audit/refereeA/`.
13. **Second review round and fresh checkout.** A first attempt at a second review round was stopped by a rate limit before it reported; its partial files were not used. Before publication a new instance with a separate context (Claude Opus 5.5) refereed the changes made after the first round, Proposition 24 and Section 9, and the two statements on the pair of order 288 separately. It found no error and no gap, and five minor points (imprecise or out-of-date descriptions of checks, a wrong file path, unfinished texts of the package); they were corrected, and the same instance read the corrections again (`AUDIT.md`, section 3; its programs, report and re-read are in `audit/referee2/`). One correction changed a program: `code/family_a_b.py` now runs u = 3 exp B instead of the smallest multiple of exp B that is 1 mod 4. The two values differ only when exp B = 1 mod 4, so the log gained the runs u = 15 for Z/5 and u = 27 for Z/9 and is otherwise unchanged. In the re-read the referee found, by reading the script, that `lean/verify.sh` would have reported success had the kernel replay by `leanchecker` failed (every recorded run printed `leanchecker: OK`); the script now stops in that case (`lean/logs/verify_after_fix_2026-12-09.log`). The reproduction commands, apart from those listed in the log as not run again, were also run from a fresh checkout of the repository with the package committed (`logs/fresh_checkout_2026-12-09.txt`); every output agreed with the published logs.

## What was tried and did not work

- A "trade" construction with groups (X1 ⋊ C_q) × (X2 ⋊ C_q): fails, because Γ_p sees the isomorphism types of the centralisers.
- For groups F_p^n ⋊ C2^k the first guess for the invariant of Γ_t (the multiset of stabilisers) was wrong; Γ_t only sees a weighted sum over each stabiliser (Proposition 23(i)).
- Colour refinement as a general test for "two exponents suffice": inconclusive for two of the pairs of order 486 (it does not separate them even with all power maps together), so a second invariant was needed.

## Reproduction

Software used: GAP 4.16.1 with SmallGrp 1.7.0, Python 3.15.2 (standard library only for all scripts of revision 2), Lean 4.33.1 with Mathlib v4.33.1, nauty 2.9.3 (only for regenerating the minimality certificate, not for checking it), tectonic for the PDF. The verifier of the minimality certificate runs in about ten seconds; every other command below ran in at most a few minutes on one core of a laptop, except the brute-force search in the last line (about half an hour) and `family_b.py 7 3` (several minutes, a group of order 2,470,629).

| Command (from this directory) | Checks | Expected output |
|---|---|---|
| `(cd lean && ./verify.sh)` | Lean build, scan for forbidden constructs, axiom report, kernel replay | the lines `leanchecker: OK` and `== done: all checks passed ==` (the exit status is also 0 when `leanchecker` is missing [technical correction of 9 December 2026: no longer; the script now stops with exit status 1 when `leanchecker` is missing or fails]); logs in `lean/logs/`. The comparison with the upstream `Defs.lean` runs only if `UPSTREAM_DEFS` names a copy of that file |
| `(cd lean && tools/test_verify_cases.sh ./verify.sh <new directory>)`, after `./verify.sh` [technical correction of 9 December 2026] | `lean/verify.sh` in three cases: package unchanged, a theorem added without the kernel check, toolchain without `leanchecker` (with and without the elan proxy) | `== result: all 4 runs as expected ==`; log `lean/logs/test_verify_cases_2026-12-09.log` |
| `(cd minimality && gap -q -A -b verify_minimality.g \| tail -1)` | Theorem 5 | `FINAL RESULT: PASS`; full log `minimality/logs/verify.log` |
| `(cd minimality && GAP=gap python3 test_verifier.py)` | the verifier rejects 15 damaged certificates | `minimality/logs/mutation_tests.log` |
| `python3 code/family_a.py 3 5 7 9` | Theorem 1 for B = Z/m | `logs/family_a.log` |
| `python3 code/explicit_bijections.py 3 5 7 9 15` | the bijections of the proof of Theorem 1(a) | `logs/explicit_bijections.log` |
| `gap -q -A -b code/family_a_ids.g` | Theorem 1(d) (m = 3); for m = 3, 5, 7, 9, 15 order, metabelian, supersolvable (part of Theorem 1(c)) | `logs/family_a_ids.log` |
| `python3 code/family_b.py 3 2` (also `5 2`, `7 3`) | Theorem 2 | `logs/family_b_3_2.log`, `logs/family_b_5_2.log`, `logs/family_b_7_3.log` |
| `python3 code/zgroups_check.py 400` | Theorem 4(i) for metacyclic presentations | `logs/zgroups_check_400.log` |
| `python3 code/classA_crosscheck.py minimality/cert gap` | Theorem 4(i) against the certificate | `logs/classA_crosscheck.log` |
| `gap -q -A -b code/two_exponents_export.g > powers.txt`, then `python3 code/two_exponents.py powers.txt` and `python3 code/two_exponents_sets.py powers.txt` | Remark 21 | `logs/two_exponents.log`, `logs/two_exponents_sets.log` |
| `(cd code && python3 elab_search.py 3 3 9)` (also `5 3 8`, `7 3 8`) | search of item 9, first runs | `logs/elab_search.log` |
| `(cd code && python3 elab_consistency.py)` | the criteria of Proposition 23 against brute force | `logs/elab_consistency.log`, to be compared with `logs/agroup2_3_5_2_2_2.log` |
| `python3 code/agroup_search.py 3 5 2 2 2` | brute-force search, p = 3, B = C2^3, n ≤ 5 | `logs/agroup2_3_5_2_2_2.log` |
| `python3 code/family_a_b.py 3` (also `5`, `7`, `9`, `3 3`, `15`) | the invariant of the proof of Theorem 1(b), computed on all elements, for u = exp B and u = 3 exp B, which represent all odd multiples of exp B modulo the exponent 4 exp B; the exponent of the groups | `logs/family_a_b.log` |
| `gap -q -A -b code/zgroups_isotypes.g` (about five minutes) | isomorphism types among the metacyclic presentations of order at most 400 | `logs/zgroups_isotypes.log` |
| `(cd code && python3 elab_search.py 3 3 13)` (also `5 3 11`, `7 3 11`, `3 4 7`, `5 4 6`, `7 4 6`) | search of item 9 with the exact test | `logs/elab_search_v2.log` |
| `python3 code/elab_orbits.py 3 4 19` (p, k, largest n; other parameters as in the names of the logs) | search of item 10 | `logs/elab_orbits_3_4_19.log` and the other logs `elab_orbits_*` |
| `python3 code/elab_iso_check.py 3 3 8` (also `3 2 10`, `5 3 7`, `3 4 5`) | Proposition 24 in small cases | `logs/elab_iso_check.log` |

In these commands `gap` stands for the GAP 4.16.1 executable. The scripts of revision 1 (below) are unchanged.

## Provenance of revision 2

Claude Fable 5.2 (`claude-fable-5-2`) in Claude Code, 8–9 December 2026, under the direction of the human researcher, who set the goals (explain the phenomenon, find families, settle minimality without external theorems, formalise, have everything refereed by separate AI instances) and the time and compute budgets. The proofs, programs, certificate and Lean development were written by the AI system; sub-agents with separate contexts built the minimality certificate and the Lean package and refereed the note. The second review round, the run from a fresh checkout and the corrections that followed were done by Claude Opus 5.5 (`claude-opus-5-5`) in Claude Code on 9 December 2026, with a further instance of Claude Opus 5.5 as referee. No human has checked the mathematics.

---

# Problem 6.1 of arXiv:2609.20516 (Fernandes–Qureshi–Reis–Ribas): ~5 versus ~2

Definitions (read from the paper, Def. 1.5 and Remark 1.6):
- G ~5 H: for every t ∈ Z, the functional graphs Γ_t (x → x^t) of G and H are isomorphic, with a separate bijection for each t.
- G ~2 H: a single bijection f satisfies f(x^t) = f(x)^t for all x and t.
- Thm 1.7: P2 = P3 = P4 ≤ P5. Thm 1.8: P2 = P5 for nilpotent groups.
- Problem 6.1: do G ~5 H with G ≁2 H exist?

## Prior art (novelty audit, 2026-12-08)
Problem 6.1 is **claimed solved** by the-omega-institute in trureturing-source-theories, docs/develop/theory/FINITE_GROUP_POWER_MAP_SEPARATION.md.
Their pair: G = P_0 ⋊ C_2 and H = P_1 ⋊ C_2, of order 2·3^7 = 4374, built from F_3-bilinear class-2 groups (Wilson's construction). **We have not verified it.**
No minimality claim was found there. So the *smallest order* of a ~5 / ≁2 pair appears to be an open refinement, and our pilot addresses it.
Also in the same ecosystem: Problem 6.2 is addressed in trureturing Problems/fernandes-2026-intermediate-group-invariant.md. google-deepmind/formal-papers-2026 formalises the paper itself.

## Pilot search (GAP 4.16.1 SmallGroups)
Method:
1. Only non-nilpotent groups are considered. ~5 ⇒ ~6 (same order multiset), and the order multiset determines nilpotency, so a ~5 pair is either all nilpotent, which Thm 1.8 excludes, or all non-nilpotent.
   Prime-power orders are skipped because p-groups are nilpotent.
2. GAP (`export.g`) groups the non-nilpotent groups of each order by order multiset (~6). For classes of size ≥ 2 it exports every element's power sequence.
3. `analyze2.py`:
   - ~2 is decided through ~3, using Thm 1.7 (P2 = P3). The test is a nauty certificate of Λ, computed from the order-coloured Hasse diagram of the cyclic-subgroup poset; this is an equivalent complete invariant.
   - Within each ~6 class, blocks are refined by the canonical form of Γ_t for t = 0..exp−1 (Γ_t depends only on t mod exp). Refinement continues while a block still holds two groups with different Λ.
   - Any surviving block with two or more Λ-classes would be a ~5 / ≁2 pair.
4. Validation:
   - `test_fgcanon.py`: the functional-graph canonical form agrees with networkx isomorphism on 3,000 random pairs.
   - `test_lamcert.py`: the Λ certificate agrees with VF2 on weighted inclusion digraphs for all 116 candidate pairs of order ≤ 72.
   - Non-vacuity: up to order 200 there are 313 classes with ≥ 2 groups. 244 of them contain groups with different Λ, and all 244 are separated by Γ_t with t ≤ 6.

## Results (2026-12-08)
**Smallest example found: order 288.** G = SmallGroup(288,610) ≅ (C3×C3):((C4×C2×C2):C2) and H = SmallGroup(288,621) ≅ (C3×C3):(C4×D8).
Both have exponent 12, are non-nilpotent, share the same order multiset, and each has 136 cyclic subgroups.
- **G ~5 H (certified).** cert_288_610_621.g gives explicit bijections f_t for t = 0..11. verify_cert.g checks f_t(x^t) = f_t(x)^t in GAP directly from the group multiplication, and the result is `true`.
  Since x^t depends only on t mod 12, this covers all t ∈ Z.
- **G ≁2 H (computational, two independent programs).** Λ(G) and Λ(H) are non-isomorphic:
  (a) pynauty certificate of the order-coloured Hasse diagram;
  (b) Homebrew nauty `dreadnaut` on the full order-coloured strict-inclusion digraph. The canonical hashes are [N3f8a8a79 35995c41 2585fa8e] versus [N375a230b 63264456 3e5ecc0], with identical colour-class sizes. A relabelling control gives an unchanged hash.
  Elementary step: a single power-preserving bijection f maps ⟨x⟩ = {x^t} onto ⟨f(x)⟩, preserving order and inclusion, so ~2 ⇒ Λ ≅. Hence Λ non-iso ⇒ ≁2. This step does not need Thm 1.7.
  No small human-readable distinguishing invariant has been found yet. Maximal-cyclic intersection patterns up to triples and local overgroup profiles all agree.
- **Further examples, certified the same way:**
  - (432,95) vs (432,96)
  - (486,165) vs (486,166)
  - (486,103) vs (486,236)
  - (486,105) vs (486,177) and (486,105) vs (486,238). Here 177 and 238 have equal Λ, so by Thm 1.7 they are ~2-equivalent.
- **Minimality (conditional).** No such pair exists of order < 288, and the complete list up to order 500 is the one above. The search covers all SmallGroups of orders 2..500 (orders 256 and other prime powers are skipped as nilpotent).
  This depends on:
  (i) Thm 1.8, nilpotent ~5 ⇒ ~2;
  (ii) Thm 1.7, the direction ~3 ⇒ ~2, used to discard pairs with isomorphic Λ;
  (iii) the fact that the order multiset determines nilpotency, by Frobenius: there are exactly |G|_p p-elements iff the Sylow p-subgroup is normal;
  (iv) the correctness of the code (validated as above).
  Note: google-deepmind/formal-papers-2026 has a Lean formalisation of the paper (MainTheorem.lean, NilpotentTheorem.lean). We have not checked whether (i) and (ii) are fully proved there.

## Status
- **Problem 6.1 itself:** prior art. A trureturing pair of order 4374 exists; we have not verified it.
- **New (pending independent verification):** a much smaller explicit pair of order 288, and the minimality of 288 under (i)–(iv). The ~5 part is GAP-certified. The ≁2 part rests on two nauty programs. A human-checkable proof of Λ(G) ≇ Λ(H) is still missing.
- **Unresolved:** a conceptual explanation of the 288 pair, and whether a single structural reason underlies all five examples.

## Reproduce
    gap -q -A -b run1.g ; gap -q -A -b run2.g          # export.g, orders 2..200 and 201..500 (about 10 min, mostly order 384)
    awk '/^G /{f="split/o"$2".txt"} {print > f}' cand_201_500.txt
    python analyze2.py cand_2_200.txt ; for f in split/*.txt; do python analyze2.py $f; done
    python fg_iso.py 288 610 621 split/o288.txt ; gap: Read("cert_288_610_621.g"); Read("verify_cert.g");
    python dre_hash.py 288 split/o288.txt 610 621
The large cand_201_500.txt (261 MB) and split/ are regenerable and can be deleted.

## Provenance
- Claude Opus 5.5 (claude-opus-5-5) in Claude Code, 2026-12-08, under the human researcher's direction, which included the instruction to exploit Thm 1.8 and use cheap invariants first.
- GAP 4.16.1 core from github.com/gap-system/gap (SHA-256 verified), with packages GAPDoc 1.6.10, primgrp 4.0.3, SmallGrp 1.7.0 and transgrp 3.6.5 (SHA-256 from the official package-infos.json). Built locally from source.
- nauty 2.9.3 (Homebrew dreadnaut), pynauty 2.8.8.1, Python 3.15.2, networkx 3.7.
- Compute: about 12 min GAP export plus about 5 min analysis. Excluding the discarded slow first analyzer attempts, this is about 25–30 CPU-minutes.
