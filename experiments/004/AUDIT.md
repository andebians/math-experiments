# Audit of revision 2

Date: 9 December 2026. All reviewers were AI instances in Claude Code whose contexts were separate from the instance
that wrote the note: referees A and B of the first round were instances of Claude Fable 5.2, the referee of the second
round an instance of Claude Opus 5.5. No human expert has reviewed the work. A referee of this kind can overlook errors;
the list below says what was checked and what was not.

Statement numbers are those of `note.pdf`.

## 1. Referee A: the mathematics of Sections 2 to 6

Report, programs and outputs: [audit/refereeA/](audit/refereeA/README.md).

Result: no error in a statement. The referee reconstructed the proofs by hand and tested Theorems 1, 2, 4 and 5 with
programs of its own. It found three one-line gaps in proofs (G1 to G3) and fourteen minor points (M1 to M14); it
called four of them necessary before circulation (M1, M2, M3, M13). An earlier state of the draft, read by the same
referee, had an incomplete induction in the tree lemma (Lemma 19) and a detour in the proof of Theorem 1(c); both were
repaired before its final reading.

| Finding | What was done |
|---|---|
| G1: the exponent 4 exp B of the two groups was stated without proof | proved in one sentence after Lemma 10; confirmed by `code/family_a_b.py` |
| G2: no argument that the case r = 3, q = 2 of the second family is the pair of order 4374 | sentence added in Section 4 (the maps are the same, with delta = zeta = -1); the theorem holds for every choice of delta and zeta |
| G3: Theorem 4(iv), one step implicit | written out (the component of 1 is the only component with more than one vertex) |
| M1: abstract and table said that Lean checks Theorem 1(a),(b); it checks (a) and the non-equivalence for cyclic B | corrected in the abstract, the table, the experiment page and the README |
| M2: the check of Theorem 4 over metacyclic presentations was described too generously: only 4 of the 931 classes contain two non-isomorphic groups, and A is cyclic there | stated in the remark after the proof and on the page; the count was re-computed (`code/zgroups_isotypes.g`); the referee's own runs for non-cyclic A are cited as such |
| M3: the proofs of Propositions 13 and 14 follow the proof of the earlier note step by step, which Section 4 did not say | stated in Section 4 and in Section 10 |
| M4: no machine check for non-cyclic B | `code/family_a_b.py` checks Theorem 1(b) and the exponent for B = C3 x C3; for other non-cyclic B there are only the referee's runs |
| M5: "independent" second check of the certificate | reworded: separately written, by the same AI system |
| M6: abstract did not say that minimality is computer-assisted; Question 26 mixed statuses | both reworded |
| M7: inaccurate sentence on what a single digraph records | reworded |
| M8: Proposition 13, role of n(1) | corrected |
| M9: citations of the source paper for Lemma 19 and Proposition 20 too strong | "cf."; Section 1.4 now says exactly what the source paper states |
| M10: Proposition 14 does not use admissibility | stated |
| M11: Theorem 1(b) holds for every odd u divisible by exp B, not only for u = 1 mod 4 | theorem strengthened; proof step re-checked; checked by computing the invariant of the proof on all elements, for u = exp B and u = 3 exp B (`logs/family_a_b.log`) |
| M12: several letters carry more than one meaning across sections | not changed |
| M13: Section 7 was a placeholder in the draft | the Lean section is in the note |
| M14: one step in the proof of Proposition 23(ii) needed a case analysis | replaced by the shorter argument the referee proposed |

Not checked by referee A: Section 7 and the Lean proofs; the completeness of the list of pairs between orders 288 and
500 (Section 8); the statement (486,177) ~2 (486,238); the citations other than the source paper; Theorem 4(i) for the
orders it skipped; Theorem 4(iv), Lemma 19 and Proposition 23 were checked by hand only.

## 2. Referee B: earlier work and attribution

Result: the account of earlier work in the first draft of revision 2 (and in revision 1) was wrong or incomplete in
several points. No earlier statement was found for the pair of order 288, Theorems 1 and 2, Corollary 3,
Theorem 4(i) to (iii), or the minimality for orders 193 to 287.

| Finding | What was done |
|---|---|
| A: the note with the pair of order 4374 was published on 2 November 2026, not on 19 November | dates corrected everywhere |
| B: the same organisation published a Lean 4 proof for that pair (merged on 19 November 2026) | cited; the note no longer suggests that the Lean proof here is the first for Problem 6.1 |
| C: an issue of 18 September 2026 reports a search with no separating pair among non-nilpotent groups up to order 192 | cited; the minimality claim now names the new part (orders 193 to 287, nilpotent and mixed pairs, the certificate) |
| D: the question of Larson is the opposite direction and is answered by the source paper | sentence corrected |
| E: "two exponents suffice" was already known for the pair of order 4374 | novelty claim restricted to the first family |
| F, G: Lemmas 17, 18, 19 and Theorem 4(iv) are results of Fernandes and Reis, Mirzargar and Scapellato, and of the source paper | attributed in Section 1.4 and in the headings; Theorem 4(iv) is listed as not new |
| H: Lemma 8 has citable special cases | cited (Larson; Qureshi and Reis) |
| I: Theorem 4 belongs to the study of groups with the same element orders | context and references added |
| J: a construction for the first part of Problem 6.2 is reported by the same organisation | mentioned in Question 25 as not checked |
| K, L: bibliographic details; placeholder section | corrected |

The authoring instance re-read the decisive sources itself on 9 December 2026 through the GitHub API: the issue text,
the merge dates of the pull requests, and the final statement of the Lean file. It did not build that Lean file and
did not examine the certificates of the search up to order 192.

Read at first hand by referee B or by the authoring instance: the source paper (arXiv:2609.20516, TeX source);
Mirzargar and Scapellato (arXiv:2010.15038); Qureshi and Reis (arXiv:2107.00584); Larson (arXiv:1707.06696); the note,
the Lean file and the issue of the-omega-institute. Not accessible: Fernandes and Reis, Discrete Math. 347 (2024)
(cited as in the source paper); Scapellato 1988 (cited as in Mirzargar and Scapellato). MathSciNet and zbMATH were not
available. The searches (arXiv, GitHub code and issue search, general web search) were not exhaustive.

## 3. Changes made after these reports, and the second round

Two things were added after referee A had read the note:

- the strengthening of Theorem 1(b) proposed by the referee (M11);
- Proposition 24 (among the groups F_p^n : C_2^k a power-preserving bijection exists only between isomorphic groups),
  the search over isomorphism types based on it (`code/elab_orbits.py`), and the corrected ranges in Section 9.

A first attempt at the second round was stopped by a rate limit before it reported; its partial files were not used
and are not published. The second round was then done by a new instance (Claude Opus 5.5) with a separate context.
It received the package as staged for publication, the reports of the first round, the version of `note.tex` that
referee A had read and the diff from it to revision 2. Its tasks, in this order: (1) the two statements on the pair of
order 288 separately, on paper and by its own computations on the groups built from Section 3 and on the two groups of
the SmallGroups library, including why the exponents checked cover every integer t and why the argument against a
common bijection applies to every bijection; (2) every change after the first round; (3) the additions after the
first round: Theorem 1(b) for every odd u divisible by exp B, Proposition 24, and whether `code/elab_orbits.py` and
its logs support the sentences of Section 9. Report, programs and outputs: [audit/referee2/](audit/referee2/README.md).

Result: no error and no gap. The referee re-derived by hand the proofs of Theorem 1(a) and (b), Lemmas 7, 9 and 10
and Proposition 24, and every changed proof step. With its own programs it confirmed both statements on the pair of
order 288 (section 4 below), Theorem 1(d), Theorem 1(b) for further u and B, Proposition 24 against `IdGroup` in
small cases, and that `code/elab_orbits.py` keeps exactly one representative per orbit in all eleven logged ranges
(its orbit counts equal the counts given by Burnside's lemma). It judged every change after the first round correct
and found that each resolves the finding it answers. It found five minor points:

| Finding | What was done |
|---|---|
| MINOR-1: Section 7 equated the power formula (Lemma 10, for all n in Z) with `Grp.pow_eq`, which is stated for natural n | corrected: integer exponents are reduced to natural ones by `Grp.zpow_eq_pow`, which uses x^(4m) = 1 |
| MINOR-2: the note cited `gap/family_a_ids.g`; the file is `code/family_a_ids.g` | corrected (the authoring instance had found the same during the run from a fresh checkout) |
| MINOR-3: Remark 16 called the 49 runs of referee A "49 further semidirect products"; each run is a pair (A, b) with one product for each conjugacy class of elements of Aut(A) of order dividing b, 292 bijections in all | reworded in the note and on the page |
| MINOR-4: `code/family_a_b.py` ran u = exp B and the smallest multiple of exp B that is 1 mod 4; for B = Z/5 and Z/9 these coincide, so the case u = 3 exp B was not checked there (for B = C3, the pair of order 288, both cases u = 3 and u = 9 were run) | the program now runs u = exp B and u = 3 exp B, which represent every odd multiple of exp B modulo the exponent 4 exp B; log regenerated (two lines added, the rest unchanged); the table in Section 1 of the note says which u were run |
| MINOR-5: texts of the package: a placeholder in this file; the README reported the result of all three referees before the second round had finished; the README attributed a check of Theorem 1(a) for B = C3 x C3 to the package, whose program checks only (b) and the exponent there; the diff given to the referee was out of date in one line (n <= 13 instead of n <= 14 for k = 5, p = 3; the note itself was right) | this section replaces the placeholder; the README now reports the two rounds as they happened and attributes the check of Theorem 1(a) for C3 x C3 to the referees' programs; the diff was only an input to the review and is not published |

Of two optional remarks on wording, one was taken up: the conclusion of Section 9 now says "among the groups of this
shape with the same p, n and k". The sentence that the groups of Section 4 depend on the choice of zeta was left as
it is; it is correct, and the referee notes that up to isomorphism they do not.

Not checked in the second round: the Lean proofs (the referee read the statements and the logs and compared the
copied definitions with a local copy of the upstream file); sources other than the local copies of the source paper
and of the note on the pair of order 4374; Section 8, Remark 21 and the content of Questions 22 and 25; Theorem 1(c),
Lemma 8 and Proposition 6, which were read but not re-verified in depth (Proposition 6 is used in Proposition
23(ii)); Theorem 2 beyond the changed sentences, which were checked by hand only; Theorem 4(i) to (iii), Lemmas 17 to
19, Proposition 20 and Theorem 5 beyond the changed sentences; the one-sided search `code/agroup_search.py`; the
large searches of Section 9 (four smaller ranges were re-run). The referee did not compile the LaTeX source; it took
the statement numbers from the PDF.

The same referee instance then read the corrections (its answer is `audit/referee2/REREAD.md`). It found MINOR-1 to
MINOR-5 and the remark on Section 9 resolved, apart from a new placeholder in this file; it re-ran the corrected
`code/family_a_b.py` for all six B, with output identical to `logs/family_a_b.log`; and it found no mathematical error
in the changes. It asked for further precision, all of which was given before publication: the experiment page no
longer cites its programs for non-cyclic B other than C3 x C3, which it did not run; section 4 now says which
computations were repeated from a fresh checkout, that the isomorphisms re-verified in GAP are those between the
library groups, and that two of the checks of Statement 2 concern all power maps only; the list above now names
everything the referee did not check; the account of the run from a fresh checkout names the commands that were not
repeated; the README of `audit/referee2/` was completed; several sentences that spoke of "the reproduction commands"
now name the exceptions; and Remark 16 now names referee A, since revision 2 had two referees with programs of their
own. It also found, by reading the script, that `lean/verify.sh` would have reported success had the kernel replay
failed (no recorded replay failed); the script was corrected (section 5).

The same referee instance checked these final corrections (its answer is `audit/referee2/FINAL_CHECK.md`). Its re-read
points are resolved. It found the change of `verify.sh` correct: it tested the shell semantics, checked that
`lake env` and `leanchecker` return a non-zero exit status on failure, and confirmed that
`lean/logs/verify_after_fix_2026-12-09.log` was produced by the final script on the same Lean sources. At its request
the description of the flaw of `verify.sh` was then made conditional, since no replay had failed, and two wordings
were made exact: the commands not run from a fresh checkout are those listed in the log, and the second-round referee
ran `code/family_a_b.py` outside a fresh checkout but not in the working copy. These last wording changes were not
read again.

## 4. The pair of order 288: the two statements, checked separately

G = G_B and H = H_B for B = C_3. GAP identifies the groups built from the presentation of Section 3 as
SmallGroup(288,610) and SmallGroup(288,621) (`code/family_a_ids.g`, `logs/family_a_ids.log`). Before publication the
authoring instance re-derived both proofs by hand, the second-round referee checked them independently (section 3),
and the computations (i) to (iv) below were repeated from a fresh checkout (section 6).

**Statement 1: Γ_t(G) ≅ Γ_t(H) for every integer t.**

- Proof: Section 3.4 of the note. Its three cases, t odd, t ≡ 0 (mod 4) and t ≡ 2 (mod 4), cover every integer, the
  negative ones and t = 0 included, and the power formula (Lemma 10) holds for every integer exponent. Each case gives
  an explicit bijection that commutes with x ↦ x^t. Re-derived by hand: the squares in Q_G and Q_H (Lemma 9); the
  bijection of Case 1, which exists because each of the four types contains as many elements with q = q⁻¹ in Q_G as
  in Q_H (8, 4, 0 and 0); the table of the numbers n(b; z) in Case 3.
- Why finitely many exponents suffice for the computations: both groups have exponent 12 = 4 · exp B, so x^t depends
  only on t mod 12, and Γ_t is the same digraph as Γ_s whenever t ≡ s (mod 12). A check of t = 0, …, 11 therefore
  covers every integer t.
- Computations: (i) for the two groups of the SmallGroups library, the certificate of revision 1
  (`certificates/cert_288_610_621.g`) contains one bijection for each t = 0, …, 11, and `code/verify_cert.g` confirms
  that both exponents are 12 and tests each bijection on all 288 elements; (ii) `code/family_a.py` compares exact
  canonical forms of Γ_t for all t mod 12 on the groups built from the definitions; (iii) `code/explicit_bijections.py`
  tests the bijections of the proof for all t mod 12; (iv) Lean: `PowerMaps.rel₅` for `G 3` and `H 3`, where the
  definition of `Rel₅` quantifies over all t : ℤ; (v) the second-round referee's own programs (`audit/referee2/`):
  exact canonical forms and an explicit isomorphism for each t = 0, …, 11, on the groups built from Section 3 and on
  the two library groups; the twelve isomorphisms between the library groups were re-verified with GAP's own
  multiplication; it also checked x^t = x^(t mod 12) for all elements directly, for −36 ≤ t ≤ 36 in GAP.

**Statement 2: no bijection commutes with all power maps; already none commutes with both x ↦ x² and x ↦ x³.**

- Proof: Section 3.3 of the note with u = exp B = 3. Let f: G → H be any bijection with f(x²) = f(x)² and
  f(x³) = f(x)³ for all x. Nothing else about f is assumed: neither f(1) = 1 nor that f preserves element orders. By
  Lemma 7(i), f maps the square roots of w onto those of f(w), so r(f(w)) = r(w) for r(w) = #{x : x² = w}. In each
  group exactly one element, w₀ = (0; z₀), has r = 84, so f(w₀) = w₀, and f maps S = {w : w³ = w₀, r(w) = 12} of G onto
  the corresponding set of H. Both sets have two elements, but r(w²) = 20 for w in S of G and r(w²) = 8 for w in S of
  H, whereas r(f(w)²) = r(f(w²)) = r(w²). This excludes every such f. A bijection that commutes with all power maps
  commutes in particular with squaring and cubing; hence G ≁₂ H.
- Why the computations exclude every bijection, not only those tried: none of them searches through bijections. Each
  computes a quantity that every bijection commuting with the maps in question preserves, and finds different values.
  (i) `code/family_a_b.py 3` computes r, w₀, S and the values r(w²) on S over all elements of the groups built from
  the definitions, for u = 3 and u = 9, which represent every odd multiple of 3 modulo 12: two elements with value 20
  against two with value 8. (ii) `code/two_exponents.py` runs colour
  refinement on the disjoint union of SmallGroup(288,610) and SmallGroup(288,621) with the maps x ↦ x² and x ↦ x³; a
  bijection commuting with both maps would carry the stable colouring of one group onto that of the other, but the
  colour histograms differ. (iii) `code/invariant.g` of revision 1 computes an invariant Φ that every power-preserving
  bijection preserves; it is 24 for G and 0 for H. (iv) Lean: `PowerMaps.not_rel₂` for `G 3` and `H 3`, where `Rel₂`
  quantifies over all bijections G ≃ H; this proof uses a different invariant (commutation between elements of order
  dividing 4 and elements of order dividing 3). (v) The second-round referee's own programs: the same invariant
  computed inside GAP on the two library groups for u = 3, 9 and −3, and colour refinement of (x ↦ x², x ↦ x³) run
  jointly on both groups, on the groups built from Section 3 and on the library groups (52 colours after 7 rounds;
  the histograms differ). Since colours are refined using x², x³ and the sets of square and cube roots, a bijection
  commuting with the two maps preserves every colour, so different histograms exclude every such bijection.
  The checks (iii) and (iv) exclude only bijections that commute with all power maps (Φ uses element orders, and
  `Rel₂` all integer powers); the statement about the two maps x ↦ x² and x ↦ x³ rests on the proof and on (i), (ii)
  and (v).

Result: both statements hold. Neither the hand check nor the computations found a gap.

## 5. Lean package

Checked by the instance that wrote the package and re-read by the authoring instance: no `sorry`, `admit`,
`native_decide`, `axiom`, `unsafe` or `implemented_by` in the sources (`lean/tools/scan_forbidden.py`,
`lean/logs/scan_forbidden.log`); the 31 audited statements depend only on `propext`, `Classical.choice` and
`Quot.sound` (`lean/logs/audit_output.txt`); a build in a fresh directory succeeded and the compiled modules were
replayed by `leanchecker` (`lean/logs/clean_rebuild_2026-12-09.log`); 319,712 values exported from the Lean
definitions agree with the Python models (`lean/tools/crosscheck.py`). The definitions of the two relations are copied
from google-deepmind/formal-papers-2026, so the statement proved is the one of that formalisation of the source paper.
`decide +kernel` is used for 33 closed statements about the two groups of order 32. No referee instance re-read the
Lean proofs line by line; the guarantee is the kernel check of the stated theorems.

The same checks passed again from a fresh checkout on 9 December 2026 (`lean/logs/verify_fresh_checkout_2026-12-09.log`:
`leanchecker: OK`, the axiom report identical to `lean/logs/audit_output.txt`). `verify.sh` compares the copied
definitions with the upstream file only if that file is supplied (`UPSTREAM_DEFS`); this comparison was run separately
against the current upstream file (git blob `d87019305a23b404e1152ec9a3bd57e35629a2d9`, last changed on
5 December 2026): all eight copied declarations are identical.

In the package as prepared, `verify.sh` would also have exited with status 0, and printed its final line, had
`leanchecker` failed: the replay was the first command of an `&&` list, which `set -e` does not stop. The second-round
referee found this when it read the corrections, by reading the script and testing the shell construct; no recorded
replay failed (the clean rebuild, the run from a fresh checkout and the run after the fix all print
`leanchecker: OK`). Before publication the line was split, so that a failure of `leanchecker` now stops the script
with a non-zero exit status, and the comment at the top of the script now names the line `leanchecker: OK` as part of
the success criterion. The changed script was run in the working copy, with the same Lean sources as the fresh
checkout and with modules that were already compiled (`lean/logs/verify_after_fix_2026-12-09.log`): exit status 0,
`leanchecker: OK`, an axiom report identical to `lean/logs/audit_output.txt`, 319,712 cross-check values with 0
mismatches, and all eight copied declarations identical to the upstream file. If `leanchecker` is not in the
toolchain, the script still skips the replay with a message and exits with status 0; so the line `leanchecker: OK`
remains the criterion. [Technical correction of 9 December 2026: since then the script stops with exit status 1
when `leanchecker` is missing or fails; see the revision history of the experiment page.]

## 6. Reproduction from a fresh checkout

On 9 December 2026 the prepared revision 2 was committed locally to a fresh clone of the repository, the commit was
cloned again, and the reproduction commands of `README.md` and `NOTES.md` were run in that clone, apart from the
commands listed at the end of the log as not run again. Commands, exit codes, run times and comparisons:
`logs/fresh_checkout_2026-12-09.txt`. Every output agreed with the published log of the same command (for the verifier
of the minimality certificate and its mutation tests, apart from lines with run times), and every number that the note
and `README.md` quote from these outputs was found in them: the counts of Section 6 (209 orders, 4429 groups, 3475
non-nilpotent, 438 classes in 25 orders with 1987 groups, 1304 blocks, 683 bijections, 3,555,130 equalities, 3517
separated pairs, by t = 2, 3, 6 in 3510, 4 and 3 cases), the 15 damaged certificates rejected, the identification
[288,610] and [288,621], the class sizes of Proposition 14 for (r, q) = (3, 2) and (5, 2), the 2907 presentations in
931 classes with 1976 bijections, the 49 groups of Remark 16, and the pairs of exponents of Remark 21. After this run
the texts were corrected and logs added (section 3), the referee material of the second round was added, and two
programs changed: `code/family_a_b.py` now runs u = 3 exp B (MINOR-4 in section 3), and its log gained two lines and
is otherwise unchanged; `lean/verify.sh` now stops when `leanchecker` fails (section 5). No other program, no
certificate and no Lean source changed; this was checked by comparing the checksums of the published files with those
of the checked-out package.

## 7. What remains unverified

- No human review.
- Theorems 2 and 4 and the minimality of 288 are not formalised. Minimality depends on GAP 4.16.1 and on the
  completeness of its SmallGroups library below order 288.
- The list of separating pairs of order 289 to 500 is taken from revision 1 and was not re-certified.
- Novelty rests on searches that were not exhaustive.
- Not repeated from a fresh checkout: the long searches (`family_b.py 7 3`, `zgroups_isotypes.g`, `elab_search.py`,
  `agroup_search.py`, the larger ranges of `elab_orbits.py` and `elab_iso_check.py`); `family_a_b.py` for B = Z/5,
  Z/7, Z/9 and Z/15, which was run only outside a fresh checkout, by the authoring instance and by the second-round
  referee; `verify.sh` with an empty Mathlib cache; and the corrected `verify.sh`, which was run in the working copy
  only.
