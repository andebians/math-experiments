# Audit 3: references and novelty

**Status.** This audit was started on 8 December 2026 as a separate instance of the model (Claude Fable 5.2).
Its brief was to check every statement of the note about earlier work, to check the references, and to search for earlier solutions.
The instance was stopped by a usage limit of the account after 233 tool calls.
It had collected its material, but it had not written a report and it left no record of its conclusions.
This report was written by the main session, which read the collected material itself.
It is therefore **not an independent audit**.
Afterwards a further instance checked the statements that the note now makes about earlier work against the sources; its report is `RECHECK.md` in this directory.

Third-party files (papers, pages, repository files; about 45 MB) were read locally and are not redistributed here.
The places where they can be retrieved are given below.

## 1. What the interrupted instance had collected

`search_log.txt` lists every search and every fetch (322 lines). In summary:

- **arXiv.** Abstract pages and all versions of arXiv:2611.19908 (Yuan; only version 1 exists on 8 December 2026) and arXiv:2208.03788 (Fried; versions 1 to 4). Keyword searches in the arXiv search interface, including searches restricted to submissions since mid-November 2026.
- **OEIS.** A179094, A271771, A047838, A354528, A354529, A358035, A356658; searches for the phrases "disorder number", "upper traceable", "traceable number", "organization number"; searches for the values of cubes (18, 107, 378, 899) and of 2 x 2 x n (18, 37, 58, 85). The last two searches gave no entry.
- **Question-and-answer sites.** Mathematics Stack Exchange and MathOverflow through the public API (questions 315544, 5111550 and 297861; keyword searches).
- **Bibliographic databases.** Crossref, DataCite, dblp, OpenAlex, Semantic Scholar, zbMATH Open: records of the references, and lists of citing works. No work citing Yuan's preprint was found; the only work found citing Fried's paper is Yuan's preprint. Zenodo keyword searches.
- **GitHub.** Code, issue and repository searches for the arXiv identifier and for key terms. Hits: `LuminaBench/solved-conjectures` and `incrediblecrab/armchair-mathematics` (both described below), and `lefttosolve2/open-math-agents` (Lean proofs for the 3 x n grid and the Aztec diamond, OEIS A354529 and A358035). The file trees of 22 further repositories that collect machine-generated solutions were searched for the topic; no further entry on this problem was found.
- **Literature on the same quantity under other names.** Okamoto, Zhang and Saenpholphat (2008); Okamoto and Zhang (2008); Kral', Tong and Zhu (preprint of the 2006 paper on upper Hamiltonian numbers); Kchikech, Khennoufa and Togni (2008); Jiang (2014); Chyau (thesis, 2017); Bantva and Liu (2022); Cui and Li (2024); Fekete (1999); Barvinok et al. (2003).
- **Web searches** (19 queries, listed in `search_log.txt`).

## 2. Findings

Each finding states what the main session verified itself.

**F1. The quantity has an older name.**
M(G) is the *upper traceable number* t+(G) of Okamoto, Zhang and Saenpholphat, *The upper traceable number of a graph*, Czechoslovak Math. J. 58 (2008), 271-287 (http://dml.cz/dmlcz/128257).
Read in the paper: the definition in the abstract; Proposition 2.3, t+(Q_n) = 2^(n-1) (2n - 1) - n + 1; Proposition 4.3, t+(P_n) = floor(n^2/2) - 1.
Both agree with Theorem 1 (`check_orderings.py`, n up to 15 and up to 60).
The earlier drafts of the note attributed the path to Bulteau, Giraudo and Vialette only (following Yuan's preprint) and cited only a Stack Exchange question for the hypercube.

**F2. Dimension two was stated in 2014.**
T.-S. A. Jiang, *The radio number of grid graphs*, arXiv:1401.6583 (25 January 2014), Theorem 3.1, states t+ of the a x b grid for a, b > 2:
(a^2 b + b^2 a)/2 - 3 if a and b are even; (a^2 b + b^2 a - a)/2 - 1 if a is even and b is odd; (a^2 b + b^2 a - a - b)/2 - 1 if both are odd.
Read in the preprint: Theorem 3.1, Lemma 3.2, Section 7.
These values equal S(D) - c(D) (`check_orderings.py`, 3 <= a, b <= 40).
The preprint is not mentioned in Yuan's preprint or in the published version of Fried's paper (text search for "Jiang", "traceable", "radio").
Section 7 contains the conjecture: "on an n-dimensional grid graph, t+ = sum of max(d_{d_i}(s)) if we can suitably place u_1 and u_n and at least one of d_i is odd".
The sum of the coordinatewise maxima is Yuan's bound U_r (Jiang's Lemma 3.2 for two dimensions; Theorem 2.3 of Yuan's preprint in general).
By Corollary 2 of the note, for r >= 3 the bound is attained exactly by the boxes with one even side.
The proof of Jiang's theorem was not examined.

**F3. The box 2 x 3 x 4 was settled on 1 December 2026.**
Repository `LuminaBench/solved-conjectures`, directory `solves/manhattan-box-24`, commit 940c54db9b (committed 2026-12-01T12:17:40Z according to the GitHub API): *The longest Manhattan path through the 2 by 3 by 4 box*, by L. M. Ayre.
Read: `README.md`, `paper.tex`, `Spec.lean`, `meta.json`, `source.json`, `verification.txt`.
The Lean statement is: there is a bijective ordering of the 24 points of length 101, and every bijective ordering has length at most 101 (Lean 4.33.1, the same Mathlib revision as used here).
The proof bounds the number of crossings of each coordinate cut, which gives 102, and excludes 102 because every step would have to cross both balanced cuts, which keeps the exclusive-or of the two side indicators constant, while each of the two classes has only 12 points.
These are the two classes of the note for k = 2.
The entry names a language model as driver and another as referee.
Its ordering was checked to be a permutation of length 101 (`check_orderings.py`).
Its Lean proof was not rebuilt here.
Its paper ends with the remark that the deficit for all higher-dimensional boxes remains open.

**F4. Dimension three was treated on 1 December 2026.**
Repository `incrediblecrab/armchair-mathematics`, directory `results/arxiv-sweeps/kill/28`.
Commit 3aa67c94e5 (2026-12-01T04:17:38Z) added the extract of Yuan's preprint, two programs (`script.py`, `round2/script.py`, each also as `.md`) and the verdict of the first; commit 24f479710a (2026-12-01T11:25:15Z) added the output and the verdict of the second.
According to the repository, the "arXiv sweeps" search for counterexamples to conjectures in recent arXiv papers; a language model extracts the statements and writes a test program for each; "a claim counts only if an independent checker ... confirms it; even then it is a lead for human review, not a result". For entry 28 no independent check is recorded.
Read in full: both programs, both verdicts, the output of the second program, the extract, the report and the README of the sweeps.

- First program. A comment states: with R(v) twice the distance to the centre and e(u,v) = R(u) + R(v) - 2 dist(u,v) >= 0, every path has 2 length = 2 sum R - R(first) - R(last) - sum e; on the even axes the sign strings are grouped into complementary pairs; all 2^(k-1) classes occur; an edge that changes class contributes at least 2 to e; each endpoint has R >= k; hence the target value is an upper bound, and attaining it requires central endpoints and an edge-loss budget of exactly 2 (2^(k-1) - 1). This is the argument of Sections 2 to 4 of the note for k >= 1. The program then finds, for 290 three-dimensional boxes of even volume up to 256, an ordering that attains the bound. Verdict: `none_found` (no counterexample to Yuan's formula).
- Second program. For each of the four parity types it searches an ordering of the "seed" box with side 2 on the even axes and side 3 on the odd axes that attains the bound, and inflates it: each sign cell is replaced by all vertices of that cell, inserted in antipodal pairs at a loss-free edge. Comments argue that the inflated ordering attains the bound for all side lengths, because all inserted edges are loss-free, the endpoints and the edges with loss stay at the vertices nearest to the centre, and both sides of the resulting identity are polynomials of degree at most 2 in each half side length, which are compared at three values each. Two inflated orderings per parity type are checked directly. Output: "all boxes with exactly k even sides, up to axis permutation, by a tight sign-cell lift (2M minus twice the predicted M = 0)" for k = 1, 2, 3, and "= -3" for k = 0, with the note "The literal all-odd formula predicts gap -1/2, but the verified gap is 1". In the notation of the note this says M(D) = S(D) - c(D) for all three-dimensional boxes. Verdict: `counterexample` (to the literal reading of Yuan's formula for boxes without even sides), with an ordering of 3 x 3 x 3 of length 107.

Assessment by the main session: by reading, the argument in the comments of the second program is correct, and together with the recorded run it amounts to a computer-assisted determination of M(D) for all three-dimensional boxes. It is not written out as a proof, and the repository does not present it as a result. The programs were not run here. The 3 x 3 x 3 ordering was checked to be a permutation of length 107 (`check_orderings.py`).

**F5. Nothing was found for dimension four and higher**, other than the hypercube (F1).
Jiang names higher-dimensional grids as future work (F2); the works citing Jiang's preprint (six in OpenAlex) and the paper of Okamoto, Zhang and Saenpholphat (five) do not treat grids of dimension three or more, judging by their titles and, for those downloaded, by text search.
Web searches for radio numbers of three-dimensional meshes gave no determination of t+ for such graphs.
The OEIS has no sequence with the values for cubes or for 2 x 2 x n.

**F6. References.**
Fried's paper is *On a conjecture of McNeil*, Math. Commun. 31 (2026), 1-10, doi:10.64785/mc.31.1.1 (Crossref record and the published PDF). arXiv versions 1 and 3 are titled *The disorder number of a graph*; version 4 has the final title and does not use the term. The earlier drafts of the note cited the paper under the old title and said that Fried calls the quantity the disorder number. (Correction after the later check: the published version proposes the name again, in its Section 3; see Section 6 below.)
The other references of the note agree with the Crossref records (Barvinok et al., J. ACM 50 (2003), 641-664; de Moura and Ullrich, CADE 28, 625-635; mathlib Community, CPP 2020, 367-381). For Fekete's paper (SODA 1999) no database record was found; the copy that was fetched has nine pages, which is consistent with the pages 337-345 given in the note.
The paper of Bulteau, Giraudo and Vialette was not read; the note now quotes it through Yuan's preprint ("[2, Theorem 8]").

**F7. Yuan's preprint.** The statements of the note about the preprint were compared with its text (version 1): Section 1.2 (previous results), Theorem 2.3 (the one-dimensional maximum for multisets), formula (6), Proposition 6.1, the table of six values, the remark on kappa_3 = 2^(k-1) - 1 ("we have been unable to prove or refute this"), and the three problems of Section 6.3. No discrepancy was found.

## 3. Changes made to the note

- Abstract, Introduction ("Earlier results", new paragraph "Two recent sources for r = 3", "What is new"), the end of Section 2, Section 7 (Problem 1 and Jiang's conjecture), the limitations and the description of the audits in Section 9 were rewritten. The claim of novelty is now restricted to: the formula for r >= 4 other than hypercubes; a complete written proof for r >= 3 with explicit optimal orderings; the characterisation of all optimal orderings; the formal proofs.
- References added: Okamoto, Zhang and Saenpholphat; Jiang; the two repositories. The reference to Fried was corrected. The attribution of the one-dimensional value was changed.
- The experiment page classifies the result for r = 3 as an independent rediscovery.

## 4. What was not done

- No independent instance completed this audit; see `RECHECK.md` for the later check of the rewritten statements.
- The programs of `armchair-mathematics` were not run and the Lean proof of `LuminaBench` was not rebuilt.
- The proofs in the papers of Jiang, Fried and Yuan were not examined.
- Google Scholar and MathSciNet were not searched. Several results of web searches were machine-generated summaries; they were used only as pointers to sources that were then read.
- A search of this kind cannot show that the formula for r >= 4 is new. The searches of 7 December had missed everything listed under F1 to F4.

## 5. Files in this directory

- `REPORT.md`: this report. `RECHECK.md`: report of the later check, with the list of what was done about each of its corrections. `recheck/`: the arithmetic program of the checking instance with its output, and its working notes.
- `search_log.txt`: the searches and fetches of the interrupted instance, extracted from its transcript, local paths removed.
- `check_orderings.py`, `check_orderings.out`: arithmetic checks of the two published orderings and comparison of the formulas of Jiang and of Okamoto, Zhang and Saenpholphat with Theorem 1. The program reads the file `round2/verdict.json` of the entry described under F4, which is not included here.
- `abs_meta.py`, `arxiv_search_parse.py`, `arxiv_search_summary.py`, `cr_dump.py`, `extract_text.py`, `oa_dump.py`, `se_dump.py`: small parsers written by the interrupted instance for the saved pages and API responses.

## 6. Corrections after the later check

The later check (`RECHECK.md`) confirmed the findings F1 to F7 and the classification, and corrected the following points of this report and of the note. The main session verified each point in the saved sources before changing the note.

- **Priority for the box 2 x 3 x 4 (F3, F4).** The heading of F3 and the earlier text of the note ("as first shown in" the LuminaBench entry) were wrong about the order of events. The first program of F4 and its verdict were committed at 04:17 UTC on 1 December 2026, the LuminaBench entry at 12:17 UTC. The verdict of the first program covers all sorted boxes with sides at least 2 and even volume at most 256 (290 boxes), so it covers 2 x 3 x 4, and it says that every checked box attains the bound that the comment of the program proves. So the value 101 was first reported there, as the output of a program, and first proved formally in the LuminaBench entry. The note and the experiment page now say this.
- **Weight of F4.** The note said that "the main idea" of the proof is in the programs. That was too little: the comments contain the argument for the upper bound in full, and the argument does not depend on the dimension; the second program contains a construction for all three-dimensional boxes. The checking instance found no gap in that construction by reading it, and its own re-implementation of the method gave orderings of length S - c for all 512 boxes with sides from 2 to 9. The note now says that for r = 3 neither the statement nor the substance of a proof is new, and that for r >= 4 the upper bound is obtained by the same argument, so that what is new there are the orderings that attain it.
- **Name of the quantity (F6).** The published version of Fried's paper proposes the name "disorder number" in its Section 3; arXiv version 4 does not use it. The sentence of the note that restricted the name to the first arXiv versions was corrected.
- **Jiang (F2).** Theorem 3.1 of the preprint comes with a proof (partly a sketch, according to the checking instance; not examined by the main session); the note said "states" and now says "gives the value, with a proof". The sentence of the note on Jiang's conjecture was corrected: the equality holds for boxes with exactly one even side; that it fails for two or more even sides follows already from Proposition 6.1 of Yuan's preprint; without even sides the proviso of the conjecture on the endpoints cannot be met.
- **Further references.** Lemma 2 of Kchikech, Khennoufa and Togni (Discuss. Math. Graph Theory 28 (2008), 165-178) gives the hypercube value in the same year as Okamoto, Zhang and Saenpholphat; it is now cited. The Lean proof for the grids 3 x n in `lefttosolve2/open-math-agents` is a formal proof of a special case of Theorem 1; it is now mentioned in the note. The optimal orderings of paths are well known (the checking instance names Chao and Liang, European J. Combin. 13 (1992), 325-334, which was not obtained); the note now says so and does not claim the description of optimal orderings as new for paths.
