# Submission assessment

This is an internal assessment of the manuscript draft of 12 December 2026, written after two rounds of simulated internal review and a focused third round. The verdict below was added after the comparison with Brešar 2004. The assessment separates four questions that are easily conflated:
- Is it correct?
- Is it new?
- Does it matter?
- Is it ready?

It is not an expert opinion.

## Verdict after the comparison with Brešar 2004

Recorded on 12 December 2026, at the researcher's request.

In its current form the draft is not recommended for submission as a standalone research paper. After the comparison with Brešar 2004, too little of its 29 pages is new.

**Known.**
- The graph-theoretic properties of G_k. Basic S-primeness follows from Brešar 2004 (Remark 4.8), and the minimal number of edges from Farley–Proskurowski 1984.
- The direction from equations to the graph, qualitatively: Evertse–Győry 1988, Thm 2′ (Remark 7.5). Only the explicit constant is new, and its derivation is routine.

**What remains.**
- The direction from the graph to equations of all lengths up to k. One fixed graph encodes all nondegenerate zero sums of length k, including those whose partial sums collide (Lemma 6.1), and dyadic splitting reduces shorter lengths to length k (Sections 5 and 6, about three pages). The argument is elementary and needs 2U = U, that is, 2 ∈ S for S-units.
- The resulting equivalence. For every admissible U, height bounds for the realizations of G_k and for the zero sums of length k determine each other explicitly. Effective bounds for zero sums of length k ≥ 4 in U_S are not known in general, so effective bounds for the realizations of G_k with k ≥ 4 are equally out of reach.
- The list conversion (Corollary 1.4) and the Lean formalization. Both are useful, but neither is a research contribution on its own.

**Options.**
1. Keep the draft as part of this documented experiment, together with its audit, simulated review and Lean development. This is the recommendation; it needs no further work.
2. Write a short note of 5–8 pages on the equivalence only, citing the graph-theoretic part and the qualitative direction. Possible venues are listed in §4. A referee may regard the result as expected.
3. Before writing such a note, ask a specialist in S-unit equations whether the equivalence is known and of interest. Nobody has been contacted. This needs the researcher's decision.

**The other results of experiment 009** are not paper candidates without a targeted novelty search. These are the effectivity levels, the family A_n, and the encoding of the equation of length 5 by A₅ (see [NOTE.md](../NOTE.md), [NOTE_An.md](../NOTE_An.md) and the [checkpoint of 11 December 2026](../checkpoint-2026-12-11/)). The notion of level belongs to the calculus of NOTE.md §12.1, and a referee may regard it as ad hoc.

This verdict is an internal assessment, not an expert opinion.

## 1. Correctness

**Machine-checked** in Lean 4.24.0, with no `sorry` and only the standard axioms (see [lean_correspondence.md](lean_correspondence.md)):
- Theorem 1.2 for all admissible U, with the stated constants;
- Corollary 1.3, (i)⇔(ii) and (i)⇒(iii);
- Corollary 1.4 (exact list conversion);
- the corner lemma 4.1 and the rook-rigidity theorem 4.2;
- the vertex and edge counts of G_k;
- the lemmas behind these, partly in integer form.

How the formal statements were compared with the manuscript:
- **By hand.**
- **Formal lemmas in `lean/Audit.lean`** for the auxiliary notions: admissible sets, S-units, heights, nondegeneracy, and the vertex and edge lists. The main theorem is also restated there with all predicates unfolded.
- **By computer, for the edge relation.** `lean/verify_arcs.sh` compares the formal edge list, including order and orientation, with an independent implementation of the recursive definitions, and its edge set with a closed form, for 3 ≤ k ≤ 10.
- **Negative tests.** These show that the audit script rejects `sorry`, `decide +native`, attributes, missing axiom reports, warnings, auto-bound implicits, type errors (with Lean's message) and wrong Lean versions, also when the toolchain is selected by a `lean-toolchain` file; and that the edge-list comparison rejects swapped, reversed or duplicated edges.

**Independently re-derived by hand** (see [proof_audit.md](proof_audit.md)):
- every proof in the manuscript, including those that are also formalized;
- the parts that are not formalized:
  - Proposition 3.7(ii)–(iv);
  - Lemma 4.4, Corollary 4.5 and Proposition 4.7;
  - Remark 5.3, Proposition 7.4 and Remark 7.5;
  - Propositions 9.1 and 9.2;
  - the remarks.

**Checked by computer for small k:**
- Proposition 3.7 (cycle lengths for k ≤ 9);
- Corollary 4.5 (k ≤ 6);
- Proposition 4.7 (k ≤ 7);
- rook-rigidity (k ≤ 7);
- the two-terminal series-parallel structure of G_k (k ≤ 16);
- the value 4 for k = 4 and S = {2} in Remark 8.1 (complete search within the proved bound).

**Remaining correctness risks:**
- the hand proofs of the statements that are not formalized, above all Proposition 4.7, Proposition 7.4 and the derivation in Remark 7.5;
- the interpretation of the formal statements, i.e. that the Lean definitions mean what the paper says. This is mitigated by the audit lemmas and by `verify_arcs.sh`.
- citations of statements in papers that were read only as abstracts, or not at all (marked in [novelty_assessment.md](novelty_assessment.md), §3).

**Simulated internal review** (three AI referees; not external peer review; see [referee_reports.md](referee_reports.md)):
- Round 1: all three recommended major revision, for literature, accuracy, presentation and reproducibility. None found an error in a proof.
- Round 2: all three recommended minor revision and found no mathematical error. One referee found an inaccurate attribution (the matching-cut bound) and suggested the derivation from Evertse–Győry that is now Remark 7.5. Another found that a computer check was narrower than described.
- Round 3, a focused check by referee A of Remark 7.5, Remark 8.1 and the attributions against local copies of the sources: all revised mathematics correct; recommendation "accept after minor wording fixes". It found that Theorem C of Győry–Hajdu–Tijdeman was cited as if it were theirs, whereas they derive it from a different 1988 paper of Evertse and Győry. This and the other wording points were fixed, and Remark 8.1 now has the sharper bound (2^{k−2})^{M−1}. Referees B and C did not take part in round 3, and the final changes were not reviewed again.
- After round 3, Brešar 2004 was read and Remark 4.8 was added. This change was not reviewed by the simulated referees.

## 2. Originality

See [novelty_assessment.md](novelty_assessment.md).

**Strongest defensible claim.** One explicit graph G_k for each k ≥ 3, independent of S, has the following properties:
- it is basic S-prime, with the minimal number of edges for an S-prime graph (both follow from known results: Brešar 2004, Farley–Proskurowski 1984);
- it carries a two-way transfer of explicit height bounds and of complete lists between its realizations and the nondegenerate zero sums of length k, for every admissible U;
- shorter lengths follow by dyadic splitting;
- the transfer, the list conversion and the rook-rigidity are machine-checked.

We found no earlier statement of this.

**Known, essentially known, or standard:**
- the rook-rigidity and basic S-primeness of G_k: established for G_3, G_4 and G_5, and for all k ≥ 4 a short consequence of Brešar 2004 (Remark 4.8);
- the sparsity bound;
- dyadic splitting;
- the qualitative content for U_S;
- the qualitative form of the direction from equations to the graph. It follows from Evertse–Győry 1988, Thm 2′, once the condition there is identified with rook-rigidity, which the manuscript does (Remark 7.5). One half is also implicit in the proof of Győry–Hajdu–Tijdeman 2016, Thm 5.1.

**Main novelty risks:**
1. Settled after round 3: Brešar 2004 was read in full. His results give the rook-rigidity and basic S-primeness of every G_k with k ≥ 4 by a short induction (Remark 4.8), so the graph-theoretic part of the paper is not new. The arithmetic transfer is not affected.
2. The literature on decomposable form equations might contain, under other terminology, a graph formulation with injectivity in place of the extra subsum conditions.
3. A referee may regard direction (b) as a routine consequence of known results, and direction (a) together with the explicit constants as too little for a research paper.

## 3. Significance

Modest. The paper gives no new finiteness, effectivity or counting result.

**What it offers:**
- one sparse graph that encodes the unit equation of length k, with explicit constants in both directions;
- an explanation of why rook-rigidity (S-primeness) is the property that lets injectivity replace nondegeneracy, and a general version for rook-rigid graphs;
- the collision recursion of Lemma 6.1, which handles degenerate auxiliary sums;
- a machine-checked core.

**Limits.**
- The constants are exponential in M(k), which grows like 2^{k/2}, and the list procedures run through at least (4λ)^{M²} tuples. The transfer is not useful for computation, and its interest is structural.
- For S = {2} everything is elementary (Remark 8.1), and the proved bounds are far from the truth: for k = 4 the bound is 4^5, while a search gives the exact maximum 4.
- For S = {2, p} and k = 4, 5, the bounds become effective through Bajpai–Bennett (k = 5) and Vojta's thesis as reported there (k = 4). This is a consequence of known results, not a new effective result.

## 4. Readiness

| Step | Status |
|---|---|
| Decision on submission | not recommended as a standalone paper in this form (see the verdict above) |
| Internal consistency, compiled PDF, figures, bibliography | done: 29 pages, no LaTeX warnings, deterministic build; all 35 bibliography entries checked against Crossref and zbMATH |
| Simulated internal review (three referees, two rounds, and a third round on Remark 7.5 and the attributions) | done; see [referee_reports.md](referee_reports.md) |
| Brešar 2004 read and compared (novelty risk 1) | done: read in full on 2026-12-12; the graph-theoretic properties of G_k follow from it (Remark 4.8) |
| Review by a human expert in S-unit equations | **missing**; necessary before any submission |
| Review by a graph theorist working on S-prime graphs | **missing**; necessary |
| Authorship, affiliations, statement on AI assistance | **missing**. The author line is a placeholder. Journals and arXiv require named human authors who take responsibility, and many require disclosure of AI use. |
| arXiv (math.NT, cross-list math.CO) | not ready until the rows above are resolved. A first-time submitter may need an [endorsement](https://info.arxiv.org/help/endorsement.html). |
| Journal | not ready until the same rows are resolved |

**Possible journals**, in order of fit. This list was written before the verdict above; it would apply only to a short note (option 2). It is not a prediction of acceptance.
1. **[Acta Mathematica Hungarica](https://link.springer.com/journal/10474)** (Springer). It published Ćustić–Hajdu–Kreso–Tijdeman (2015) and Győry–Hajdu–Tijdeman II (2016) on difference graphs of S-units.
2. **[Publicationes Mathematicae Debrecen](https://publi.math.unideb.hu/)**. It published Ruzsa's paper on the difference graph of S-units (2011) and Győry's papers that introduced such graphs (1980, 1982). It is the home journal of the Debrecen school working on unit equations.
3. **[Journal of Number Theory](https://www.sciencedirect.com/journal/journal-of-number-theory)** (Elsevier). It published related work on vanishing sums of units (Bertók–Győry–Hajdu–Schinzel 2018). It is more competitive, and the paper's modest significance is a risk there.

A purely graph-theoretic venue (e.g. *Discrete Mathematics*) does not fit: novelty risk 1 was settled against the graph-theoretic part (Remark 4.8), and the arithmetic part would be out of scope there.
