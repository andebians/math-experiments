# Technical review of Reconstructing power maps from exponent pairs

12 December 2026 · [Reviewed manuscript](https://github.com/andebians/math-experiments/blob/523e4c562658cc9c2864e90dc363cb6f63f15a69aaf2f2d89fc9164e2731f14b/experiments/010/paper.md) · AI self-review, no independent refereeing

**Recommendation — revise before submission.** I found no counterexample or fatal proof error in Lemma 1, Theorems 2–4 or Proposition 5. The most useful contribution is the recovery of intersection counts from separately matched views. The literature discussion understates overlaps. Two applications use more tests than their own proof needs. The claims in Section 7 imported from longer notes should remain separate from the main theorem chain pending a specialist audit.

## 1. Changes in priority order

### A. Distinguish the previous separation from the new reconstruction problem

Sections 1 and 8 should credit the earlier work directly, including the following distinctions.

* [Fernandes, Qureshi, Reis and Ribas](https://arxiv.org/abs/2609.20516), Problem 6.1, compare separate witnesses with a global one. [Larson](https://arxiv.org/abs/1707.06696) provides earlier partition context. The pairwise question used here is already explicitly asked at the end of [004](../004/note.tex).
* The Omega Institute's [separation note](https://github.com/the-omega-institute/trureturing-source-theories/blob/dev/docs/develop/theory/FINITE_GROUP_POWER_MAP_SEPARATION.md), Theorem 1.3 and Section 5, specifically rules out a common witness for squares and cubes for its example. Thus even the strict first step is already present externally.
* The [PowerDigraphs entry](https://github.com/yachi/lean-playground) also identifies SmallGroup(288,610) and SmallGroup(288,621), exactly the identifiers in 004, Theorem A(d). I did not run its Lean build or establish discovery order. Cite it without inferring priority.
* Proposition 5 is a useful application of the classical homomorphism-count method already cited. The entropy inequality is standard too. Focus novelty claims, if any, on which statistics the power pairs determine and how the resulting class matchings can be combined.

This was a targeted search by source identifier, group IDs, power-map equivalences and simultaneous bijections. I found no exact duplicate of the exponent-42 recovery arguments in the sources examined. This is not a novelty certificate. In particular, adjacent work on reconstruction of finite actions and combinatorial projections still merits a separate search.

### B. Sharpen Section 5 from four pairs to two

**Lemma.** Suppose on each odd axis, within each fixed involution degree D, either P is constant or Q is constant. The choice can vary by degree and axis. Just the cut (21,2) and weight (28,36) suffice.

**Proof.** The cut sees the entire P partition and D. The weight sees the Q partition together with D. Thus either constancy transfers on its own side. Within a degree block the sole row or sole column of the intersection table is fixed by its marginal. Use the gluing step of Theorem 3, reserving the origin. No joint row counts are needed.

In the indecomposable example at manuscript line 99, P is constant in every Z block. On Y the only varying P occurs at degree 1 + |A|, where Q is constant. Consequently that family illustrates the lemma. To motivate entropy itself, include a genuinely varying conditional table. For instance in the product of the symmetric group on three letters squared with the nonabelian group of order 21, choose Y points supported in exactly one symmetric factor. The two choices have the same X degree and distinct P. The independent last coordinate changes Q. This is exactly the distinguishing feature of Corollary 3.1.

### C. Sharpen Theorem 4 with an odd factor from four pairs to three

Keep (21,2), (28,36) and (28,9). Delete (36,35). The support alignment in Section 6.1 uses only the first two. On Z each active coordinate has X profile consisting just of 0 and an inactive coordinate has the full local X profile. The odd factor contributes only its identity to X. Hence the entire Z-side P is a function of support. This transfers via the cut labelling. Once the probes have aligned support and Q, the Z intersections are forced without the Z cut. On Y retain the conditional entropy proof using (28,9). This is an upper bound, with no minimality claim. The original four-pair statement remains valid.

## 2. Proof audit

* **Lemma 1 and Theorem 2, lines 25–59.** Separating 0 before matching generator sets is essential. In the link case a different maximum fibre cannot be a proper subdiagram of equal size, since forgetting the base injects its points and identifies the two images. In the complementary case the unit on the face containing 2 cannot detect the 2 coordinate. This is harmless because every other face unit fixes it. State explicitly that the sixth iterate of each chosen cut's second map projects onto the face. The nine tests are sufficient. No lower bound follows from this argument.
* **Theorem 3, lines 65–79.** The cut supplies a multiset, with no identified row labels. That suffices since only joint entropy is used. The marginal information required for gluing really is available from the two other witnesses. For clarity add the exact integer test in [entropy.md](entropy.md) and explicitly mention that equality in the logarithm bound excludes positive proposed mass on any empty joint cell.
* **Theorem 4, lines 107–142.** The ratio is evaluated on all labelled cut pairs. The weight matrix certifies the equality only on edges. Equality of the two total counts closes the trivial-factor case. With an odd factor one must prove every index has probes in the comparison group. The missing-edge component count does so. Permuting the identical reference factors is legitimate. The probes alone do not align the individual points.
* **Section 7, lines 150–158.** Replace “any nonempty set of common neighbours” with “the full common neighbourhood, if nonempty, counting original elements”. Arbitrary subsets do not satisfy the congruence. For the 117-state example identify the field of each colour explicitly and give the state count. For the stronger structural summary cite the individual lemmas and external classification sources directly, or leave it as related work. This review does not certify the full chain of companion classifications.
* **Proposition 5, lines 164–178.** The quotient induction works for labelled unary operations and the constant identity map guarantees strictly positive counts. Separate the imported example from the new statistic. Add the two square-root rows from [NOTE.md](NOTE.md) so the numerical gap can be checked locally. The result says nothing about existence of a strict second step.

## 3. Reproduction and adversarial checks

The 26 original SHA-256 entries matched the reviewed revision. All ten original Python scripts completed with assertions enabled. The separate [review checker](review_check.py) imports none of those scripts. Run **python3 review_check.py** with Python 3.10 or later.

* All 4096 labelled graphs with two nonzero generator sets on each axis give 640 full types. The X cut restricted to singletons, odd weights and joint type sizes give 636 observation classes. All 542 classes containing a passing reference have a unique full type. With so few atoms the simple lemma also passes in exactly those 542 classes.
* With four Y atoms in a fixed two-by-two arrangement the checker tries all 256 odd incidence matrices. Four observation classes exhibit independence with neither marginal constant in the relevant degree block. All four are unique with joint sizes. Omitting those sizes makes four coarse buckets containing a passing reference ambiguous. This tests the selected statistics only. It does not prove necessity of any power pair.
* A separate support enumeration checks one through three factors of order 42, with and without an odd factor of order 21. The Z profile is determined by support throughout.

The graph tests allow abstract incidence systems that need not arise from groups. They do not exhaust finite groups, prove unrestricted reconstruction or replace a second human reading.
