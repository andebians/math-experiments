# Later check of the statements about earlier work (8 December 2026)

This is the report of a separate instance of the model (Claude Fable 5.2), reproduced by the main session.
The instance was asked to check every statement that the rewritten note makes about earlier work, priority and novelty against the saved copies of the sources, to look for errors rather than for confirmation, and to make its own searches for work on dimension four and higher.
It was given the note and the saved third-party material, not the report of the main session (`REPORT.md`), and it wrote its own programs.
Its arithmetic program with its output and its working notes are in `recheck/`; its re-implementation of the inflation method of the third-party program (item 6(c)) follows that program closely and is not redistributed.
The text below is its report as delivered, with editorial changes that do not touch the findings: local file-system paths and the names of saved copies are replaced by descriptions or omitted, a GitHub login name is omitted, the sections are marked as headings, and a wrong theorem number in correction D is replaced by a description.
What the main session did about each correction is listed at the end.
Line numbers ("l. 43-47") refer to the text extractions of the sources that were saved during the audit; these files are third-party material and are not redistributed.

---

## Report of the independent checker (prior work, priority, novelty) on the note

Preliminary remark. The note changed while I was checking it: the source had a modification time of 18:21 when I first read it and 18:31:45 (713 lines) when I re-read it. Three passages I had already flagged were rewritten in between: (i) "the OEIS and Fried call it the disorder number"; (ii) Jiang "gives the value, with a proof"; (iii) the Jiang sentence in Section 7. My verdicts refer to the current (18:31) text; where the task quoted the older wording I say so. A file `audit/novelty/REPORT.md` (18:26) appeared during my work; I did not create it and did not read it. All my files are in the directory `audit/novelty2/` of the research directory (NOTES.txt, check_formulas.py, check_inflation_idea.py, gh_*.txt, arxiv_abs_2611.19908*_now.html). No third-party code was executed.

### 1. Okamoto, Zhang and Saenpholphat

- M(G) = t^+(G): CONFIRMED. Abstract (l. 43-47): t^+(G) = max d(s) over linear orderings s of V(G), d(s) = sum of graph distances of consecutive vertices.
- Proposition 4.3: CONFIRMED (l. 508-510): for n >= 2, t^+(P_n) = floor(n^2/2) - 1.
- Proposition 2.3: CONFIRMED (l. 237-239): for n >= 2, t^+(Q_n) = 2^(n-1)(2n-1) - n + 1, which equals r2^r - r - 2^(r-1) + 1 (own check r = 1..24, also equal to S - c). Stated there for n >= 2 only (n = 1 is trivial).
- Bibliographic data: CONFIRMED (paper header and the record of the Czech Digital Mathematics Library): Czechoslovak Math. J. 58 (2008), no. 1, 271-287; author order Okamoto, Zhang, Saenpholphat.

### 2. Jiang

- Theorem 3.1: CONFIRMED on the PDF, p. 4 (the text extraction garbles the third case): for a, b > 2, t^+(G_{a,b}) = (a^2b+b^2a)/2 - 3 [both even]; (a^2b+b^2a-a)/2 - 1 [a even, b odd]; (a^2b+b^2a-a-b)/2 - 1 [both odd]. Equal to S - c: algebraically (S = (a^2b+ab^2)/2, minus a/2 for b odd, minus b/2 for a odd; c = 3, 1, 1) and numerically for all 3 <= a, b <= 120, 0 mismatches (check_formulas.py). The formula would be wrong for 2 x odd; Jiang excludes sides 2.
- Current wording "gives the value, with a proof": CONFIRMED. A proof is given (pp. 6-8, Cases A-C); it is partly a sketch (Case C: "we may verify ..."). Jiang's Section 7 says "we also determined the upper traceable number on all grid graphs".
- Not cited by Yuan or Fried: CONFIRMED. Yuan's six references do not contain it; no occurrence of "Jiang", "radio", "traceable" in Fried's published version, v1, v3, v4 (v2 text not at hand).
- Conjecture (Section 7): "We conjecture that on an n-dimensional grid graph, t+(G_{d1,...,dn}) = sum_i max(d_{d_i}(s)) if we can suitably place u_1 and u_n and at least one of d_i is odd." The note's paraphrase in the Introduction: CONFIRMED.
- U_r = S - k is the sum of the coordinatewise maxima: CONFIRMED (Yuan Theorem 2.3 gives the exact maximum of each coordinate sum, formula (6) sums them; for sides >= 2 and r >= 2 all mu_i >= 2; Jiang Lemma 3.2 is the case r = 2; own check: Lemma 3.2 sum = U_2 = S - k).
- Section 7 sentence. Old wording quoted in the task ("holds for these boxes and fails for all others, wherever the endpoints are placed"): correct as a statement about the equality (Corollary 2), but INACCURATE as a statement about the conjecture: for all-odd boxes Jiang's proviso on the endpoints is exactly what fails (his own Case C: "condition (1) cannot be satisfied as there is only 1 vertex in the intersection of the medians"), and the failure for k >= 2 is already in Yuan (Proposition 6.1(a); 2x2x3 and 2x2x5 in his table). Current wording (holds for exactly one even side; fails for two or more even sides "which follows already from kappa_r >= 1 [yuan, Proposition 6.1]"; all-odd: proviso presumably not met): CONFIRMED, both defects are repaired.

### 3. Yuan (arXiv:2611.19908v1, 15 November 2026; read completely)

All CONFIRMED:

- r = 2 solved: Theorem 1.1, all m, n >= 2; equal to S - c for 2 <= m, n <= 120 (own check).
- "[yuan] cites [bgv, Theorem 8]".
- Bound (6); for sides >= 2, r >= 2 it is S - k (own check r = 2, 3, 4).
- kappa_r; Proposition 6.1: kappa_r >= 1 if at least two sides even or all odd.
- Six values: 2x2x2, 2x2x3, 2x2x4, 2x2x5, 2x3x3, 3x3x2; N <= 20; the last two differ only in the order of the sides. All six agree with S - c.
- "consistent with kappa_3 = 2^(k-1) - 1 ... we have been unable to prove or refute this".
- Section 6.3: three problems; "the smallest unresolved case is 2 x 3 x 4 (N = 24)". Paraphrases of Problems 2 and 3 are faithful; a labelling is a bijection V -> [N] with v_t = sigma^{-1}(t).
- Only v1 exists (fetched today; v2 returns 404).

Remarks, no correction needed: "proved" refers to an unrefereed v1 whose lower bounds are taken from Fried's Lemmas 4-7; Yuan's own phrase "reduces the question to boxes with exactly one even side" is inconsistent with 2x3x4 (two even sides), the note does not repeat it.

### 4. Fried

All CONFIRMED: "On a conjecture of McNeil", Math. Commun. 31 (2026), no. 1, 1-10, DOI 10.64785/mc.31.1.1 (paper header, Crossref). Abstract: "We determine the maximum length of a walk on the grid graph P_m x P_n, up to an additive error of 1" (one of the families, m odd and n even, is exact). arXiv v1 (7 Aug 2022), v2 (11 Aug 2022), v3 (15 Aug 2022) titled "The disorder number of a graph"; v4 (28 Nov 2023) "On a conjecture of McNeil". Current sentence "the OEIS and Fried call it the disorder number": CONFIRMED (OEIS A179094 name "Disorder number of the n X n grid graph"; published version, Section 3: "We propose to call M(G) the disorder number of G"). McNeil's conjecture is in A179094 ("A possible formula ...?", 26 Aug 2010).

### 5. LuminaBench (solves/manhattan-box-24; all files read)

- States and, by its own files, proves in Lean that M(2x3x4) = 101: CONFIRMED. Theorem `result`: (exists p bijective with boxLength p = 101) and (for all bijective p, boxLength p <= 101); verification.txt: "Lean kernel: exit 0", axioms propext, Classical.choice, Quot.sound. I did not compile it.
- Date, author, commit: CONFIRMED. paper.tex: Luke Michael Ayre, 1 December 2026; GitHub API: 940c54db9b4a2618f02073466224df326cd640c5, 2026-12-01T12:17:40Z, "Add verified solve manhattan-box-24".
- Argument: CONFIRMED as the k = 2 case of the note's Section 2. Weight = twice the Manhattan distance to the centre; class = exclusive-or of the x-side and the z-side (the two pairs of antipodal quadrants); a change of class costs; endpoints weigh >= 2; total 104. "Antipodal pairs of orthants" is the note's wording, not the source's.
- Ordering, own arithmetic: permutation of the 24 points, tex list equals the Lean path, length 101, one change of class, central endpoints; S = 104, U = 102.
- "as first shown in [lumina]" (Section 7): NOT SUPPORTED. See 6(e): the armchair verdict that lists 2x3x4 among 290 boxes attaining the bound was committed 8 hours earlier on the same day.

### 6. armchair-mathematics, entry 28 (both programs read completely as text)

(a) CONFIRMED. Program 1, comment before tight_path: "Let R(v) be twice the L1 distance to the box center, and let e(u,v) = R(u) + R(v) - 2*dist(u,v) >= 0. Every path has 2*length = 2*sum(R) - R(first) - R(last) - sum(e). ... On the even axes, group sign strings into complementary pairs. All 2**(k-1) classes occur. An edge changing class agrees in sign on at least one even axis, contributing at least 2 to e. Each endpoint has R >= k. Thus target(d) is an upper bound, and attaining it requires central endpoints and an edge-loss budget of exactly 2*(2**(k-1)-1)." target(d) = S - c for k >= 1. Program 2, comment in upper(): "Distinct endpoints cost at least k in total, or at least 1 if the center is a single vertex. Moving between different even-sign classes modulo negation ... costs at least one more unit. Every class occurs."; upper() = S - c for every 3D box, all-odd included. This is the complete upper-bound argument, and nothing in it depends on the dimension.

(b) CONFIRMED. Docstring of program 2: "A seed box has side 2 on each even axis and 3 on each odd axis: one vertex per sign vector. Search for a tight seed path, then inflate its sign cells to arbitrary sizes." Recorded output: "all boxes with exactly 1 even sides, up to axis permutation, by a tight sign-cell lift (2M minus twice the predicted M = 0)", the same for 2 and 3 even sides, and "exactly 0 even sides ... = -3"; witness 3x3x3, U3 = 108, M = 107. Translation: predicted 2M = 2U - (2^k - 2); so k >= 1 gives M = U - (2^(k-1) - 1) = S - c, and k = 0 gives 2M = (2U + 1) - 3, M = U - 1 = S - 1 = S - c. The recorded 27-point ordering is a permutation of length 107 (own check). Not mentioned in the note: program 1 also constructs orderings (seed on the 2/3-box, splicing of reflected pairs, fallback search) and its verdict reads "290 boxes: all integer 2<=a<=b<=c with abc even and (abc,a,b,c)<=(256, 4, 8, 8) ... Every checked box attained the proved upper bound" (my enumeration also gives 290 boxes, 2x3x4 among them).

(c) Judgement by reading. I found no mathematical gap; the gaps are in what is written down and verified.

- Polynomial-identity step: valid. lifted_score(q) and upper(2q+p) have degree <= 2 in each q_i, so equality on {1,2,3}^3 gives equality for all q >= 1, i.e. all sides >= 2 of the given parities; other axis orders by symmetry. But it proves only "closed-form score = upper bound".
- That the closed form is the length of the inflated ordering rests on the comment "All inserted edges are lossless, and the endpoints and costly edges stay anchored". The program checks this directly for two boxes per parity type only (the seed box and q = (2,3,4)).
- The claim is true for all sizes, by reading lift() and insertion_sites(): the cells partition the box; each anchor is emitted once; the non-anchor vertices of s and -s are emitted once at the single site of the pair (reflection maps cell s onto cell -s, anchor to anchor); inserted steps are s <-> -s or use a loss-free seed edge, and any vertex of cell s to any vertex of cell t is loss-free when the sign vectors share no nonzero sign; a site "after" cannot sit at the tail of a costly edge nor "before" at its head, so costly edges join anchors with the seed's loss; index 0 cannot be "before" and the last index cannot be "after", so the endpoints are anchors.
- Beyond reading: my own re-implementation of the method (check_inflation_idea.py, own code) gives permutations of length S - c for all 512 boxes with sides 2..9.
- Missing in the source: a written proof; the seeds for k = 1, 2, 3 (only the 3x3x3 ordering is recorded); any human check.

(d) CONFIRMED. report.md: "A claim counts only if an independent checker (a separate GPT-6.2 Astra call) confirms it; even then it is a lead for human review, not a result." The README of the sweeps: "`none_found` applies only to the range searched". leads.md: "Nothing here is a published result." Entry 28 is not among the leads, triage, red-team or paper-check lists in the saved files; its report row is "none_found | 290 boxes ...".

(e) CONFIRMED (GitHub API). 3aa67c94e508..., 2026-12-01T04:17:38Z: kill/28/{related.md, script.md, script.py, verdict.json} and round2/{script.md, script.py}. 24f479710a9c..., 2026-12-01T11:25:15Z: adds round2/{stdout.txt, verdict.json}. Git blob hashes of the six saved copies equal those on GitHub. So both programs and the 290-box verdict were public at 04:17 UTC, the "all boxes" output at 11:25 UTC, the LuminaBench commit at 12:17 UTC. leads.md is headed "State on November 30, 2026, 6:30 PM, for the first 50 conjectures".

(f) Fairness. The description in "Two recent sources" is accurate and does not overstate. Two points understate slightly:

- "the statement of Theorem 1 and the main idea of its proof are not new" (also the abstract): true, but the source holds more than the main idea: the full upper-bound argument, and a construction for all 3D boxes that is correct on inspection.
- "What is new": "formula for r >= 4 (other than hypercubes)": nothing found against it; the upper-bound half is the armchair argument verbatim, new is the construction. "complete written proof for r >= 3 ... not depending on a computer search": justified (armchair searches its seeds, nothing is written out). "description of all optimal orderings": justified for boxes in general; the armchair comment gives the aggregate criterion, which the note acknowledges; for r = 1 extremal arrangements are presumably classical (Chao-Liang 1992; content not at hand, NOT VERIFIABLE). "machine-checked proofs ... for all boxes": justified with "for all boxes"; special cases existed (2x3x4 in [lumina]; 3 x n, see item 7).

### 7. Further searches

- Nothing contradicts the claim for r >= 4. GitHub code search for "2611.19908": only LuminaBench and armchair (plus two numeric coincidences); four repository searches: nothing. arXiv: only v1 of 2611.19908. Five web searches (upper traceable number of grids; the arXiv id; radio k-labelling of multidimensional grids; disorder number in 3D; maximum TSP on a d-dimensional box): no determination of M(D) for r >= 3 other than the two repositories.
- Candidates for citation, all from the saved material:
  1. Kchikech, Khennoufa, Togni, Radio k-labelings for Cartesian products of graphs, Discuss. Math. Graph Theory 28 (2008) 165-178. Lemma 2: t^+(H_n) = 2^(n-1)(2n-1) - (n-1), the hypercube value, same year as [ozs] (an extended abstract of the same title is ENDM 22 (2005) 347-352; content not at hand). Lemma 3: t^+ <= 8p^3 - 1 for the 2p x 2p grid. Theorem 1 (quoted from their reference [6]): the radio k-chromatic number equals (n-1)(k+1) - t^+(G) for k >= 2 diam(G) - 2, so Theorem 1 of the note determines it for all boxes in that range.
  2. Repository lefttosolve2/open-math-agents: statements/oeis-a354529.lean (commit d0acbcaa98, 2026-11-28T21:28:53-05:00) and proofs/oeis-a354529.lean: a Lean proof that the disorder number of P_3 x P_n equals OEIS A354529 for all n >= 1 (this is S - c for 3 x n), by the same centre-distance argument. Date of the proof file not obtained (GitHub returned errors four times); it existed on 8 December, 08:33. Also proofs/oeis-a358035.lean (Aztec diamond; commit cbed1655e5, 2026-11-29). Dimension 2 only, no conflict with the r >= 4 claim, but an earlier machine-checked special case of Theorem 1 that the note does not mention.
  3. Chao, Liang, Arranging n distinct numbers on a line or a circle to reach extreme total variations, European J. Combin. 13 (1992) 325-334 (metadata only): the classical source for r = 1.

### 8. Bibliography

All entries agree with the saved records: [lumina], [armchair] (GitHub API); [bfjtww] J. ACM 50 (2003) 641-664; [bgv] LIPIcs 191, no. 11, 11:1-11:15; [dominus] MSE 315544 (27 Feb 2013) and A271771; [fried]; [jiang] (single version, 25 Jan 2014); [lean4] CADE 28, 625-635, 2021; [mathlib] CPP 2020, 367-381 (proceedings title has "International Conference"); [oeis]; [ozs]; [yuan]. NOT VERIFIABLE from the saved records: the end page 345 of [fekete] (the saved text starts on p. 337) and the LNCS volume number 12699.

### Corrections the note needs

A. Section 7, Problem 1 (error of priority). Change "and M(2x3x4) = 101, as first shown in [lumina], and" to "and M(2x3x4) = 101, as proved formally in [lumina] (the first program of [armchair], committed some hours earlier on the same day, already lists this box among 290 boxes for which it reports an ordering attaining the bound), and".

B. Introduction, "Two recent sources" (understatement; recommended). Change "So for r = 3 the statement of Theorem 1 and the main idea of its proof are not new." to "So for r = 3 the statement of Theorem 1 is not new, and neither is the substance of a proof: the comments give the upper-bound argument in full, and it does not depend on the dimension; the second program contains a construction for all three-dimensional boxes whose correctness for all side lengths is asserted in its comments and checked there for two boxes of each parity type." In the abstract change "the formula and the main idea of its proof are contained in" to "the formula, the upper-bound argument and a computer-found construction are contained in".

C. Same paragraph (completeness; recommended). After "its entry for [yuan] consists of two programs." add "The first reports orderings attaining the bound for the 290 boxes with even volume at most 256 (sides sorted)."

D. "What is new" (precision; recommended). Change "the formula for r >= 4 (other than for hypercubes);" to "the formula for r >= 4 (other than for hypercubes; its upper bound is the argument of [armchair], new is the matching construction);". After "for all boxes (Section 8)" add, if item 2 of Section 7 above is third-party work, "(formal proofs existed for 2x3x4 [lumina] and for the grids 3 x n in the repository lefttosolve2/open-math-agents, file proofs/oeis-a354529.lean)". Before claiming the theorem on optimal orderings as new also for r = 1, check Chao-Liang (1992).

E. "Earlier results" (optional). Change "which is [ozs, Proposition 2.3]; see also [dominus]" to "which is [ozs, Proposition 2.3] and Lemma 2 of Kchikech, Khennoufa and Togni (Discuss. Math. Graph Theory 28 (2008), 165-178), for r >= 2; see also [dominus]".

F. Limitations (NOT VERIFIABLE). "made on 7 and 8 December 2026": the saved search material in audit/novelty is all dated 8 December (08:01-09:01); keep "7 and" only if the main session's own records show searches on that day.

G. No change needed for the three passages rewritten at 18:31 (names sentence; Jiang "with a proof"; Jiang conjecture in Section 7); optionally "with a proof, in part only sketched".

### Overall verdict on the novelty classification

The classification is sound. For r <= 2 and hypercubes the formula is known (Jiang 2014 for sides > 2, Yuan 2026 for all rectangles, OZS 2008 for paths and hypercubes). For r = 3 the note is a rediscovery: on 1 December 2026 the armchair entry asserted S - c for every three-dimensional box, with the full upper-bound argument and a construction that is correct on inspection, though unwritten, unreviewed and classed by its own repository as at most a lead; LuminaBench formally proved 2x3x4 the same day. The note says this, a little too modestly ("main idea"), and wrongly gives LuminaBench the word "first". For r >= 4 other than hypercubes I found no earlier determination of M(D) in the saved material, on GitHub, on arXiv or in five web searches; the upper bound there is the known argument, the construction and hence the formula appear to be new, and the hedge in the Limitations is appropriate. What the note adds for r >= 3 is as claimed: a written proof, search-free orderings in every dimension, the characterisation of optimal orderings, and the formalisation for all boxes. The statement "we learned of both after our proofs were complete" is consistent with file times (Lean modules 07:10-07:51 and final build 07:53 on 8 December; the two sources downloaded 08:06-08:09) but cannot be verified beyond that.

---

## What the main session did (8 December 2026)

The three passages mentioned in the preliminary remark had been corrected by the main session from the interim notes of the checker, while the check was still running.
Before acting on the report, the main session read the two programs of entry 28 and the saved copies of the files named in items 5, 6 and 7 again, and confirmed the commit times, the range of the 290 boxes (all sorted boxes with sides at least 2 and even volume at most 256, so 2 x 3 x 4 is among them), Lemma 2 of Kchikech, Khennoufa and Togni, and the statement and proof files for the 3 x n grid.

| Correction | Action |
|---|---|
| A | Adopted. Section 7 of the note now says that the value for 2 x 3 x 4 was proved formally in LuminaBench and that the first program of armchair-mathematics, committed some hours earlier, reports that the bound is attained for 290 boxes including this one. The experiment page was corrected in the same way. |
| B | Adopted in shorter form. Abstract: "the formula, the argument for the upper bound and a construction found by computer search are contained in the source and the recorded output of programs ...". Introduction: the comments give the argument for the upper bound in full and it does not depend on the dimension; the construction of the second program is described with the remark that its correctness for all side lengths is asserted in a comment and checked by the program for two boxes of each parity type; "the statement of Theorem 1 is not new, and neither is the substance of a proof". |
| C | Adopted: "The first program reports that the bound is attained for the 290 boxes of even volume at most 256 (sides sorted)." |
| D | Adopted. "What is new" now says that for r >= 4 the upper bound is obtained by the argument just mentioned and that the orderings attaining it are new; that the optimal orderings of paths are well known; and that formal proofs of special cases exist for 2 x 3 x 4 (LuminaBench) and for the grids 3 x n (lefttosolve2/open-math-agents). The paper of Chao and Liang was not obtained; it is not cited. |
| E | Adopted; the paper is reference [9] of the note. |
| F | Kept. The first run of 7 December included a search for earlier work (web and arXiv searches, recorded in the write-up of that day, `first_run/RESULT.md`, Section 10); it is the search that missed the sources listed here. |
| G | No change; the proof of Jiang's theorem was not examined by the main session, so the note does not characterise it. |

To stay at eight pages after these additions, the last sentence of Section 8 was shortened and the list of references was set in a smaller size.
The corrections were made by the main session and were not seen again by the checking instance.
