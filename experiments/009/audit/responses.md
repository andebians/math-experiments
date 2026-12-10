# Responses to referee report 1

The findings are numbered as in [referee_report_1.md](referee_report_1.md). Unless a response says otherwise, the change was made before the first publication (commit 53ba3be, 10 December 2026, about 15:08 CET). Changes marked "later" are in the follow-up commit of the same day. A second reading of the corrected files by the same referee is in [referee_report_2.md](referee_report_2.md).

1. **Novelty caveat missing.** Adopted.
   - README ("Novelty and prior art"): no targeted search was made, and Evertse–Győry (2015) and Győry's earlier papers on graphs were not consulted. The A_n results came after the literature search and were not checked. The notes call Lemma 4′ standard and probably known.
   - Page: the classification says the same in short.
   - The site-wide entries in the root `index.html` and `README.md` now say "novelty not checked by a targeted search" instead of "new as far as checked".
2. **Theorem B cross-check overstated.** Adopted. README and page now say that only the construction was re-implemented and checked on all non-degenerate integer vectors with |v_i| ≤ 12, and that the exact case analysis was not re-implemented.
3. **Five terms versus level.** Adopted.
   - README and page separate Theorem A (five terms suffice, by Lemma 4′) from the level, which was computed only for n ≤ 7.
   - NOTE.md §12.6 marks the general claim Stufe(A_n) ≤ 5 as conjectured, explains why the proof idea is incomplete (NOTE_An.md §5), and points to Theorem A for the five-term statement.
4. **"Two graphs have level exactly 6" is ambiguous.** Adopted in the README with the suggested wording. The same sentence in the page's abstract was corrected later.
5. **Reproducibility.**
   - Before the first publication: the README named the commands that were not recorded, and the 12-vertex command was added to NOTE.md §11.
   - Later: all missing commands were recovered from the session's command history and added to NOTE.md §11. They are the 9- and 10-vertex searches, the merging of the 11-vertex parts, the derived lists, the runs behind the `t3_*` and `w_lower` logs, and the second run in `lemma4b_check.log`. Then every run of that block except the 12-vertex search was repeated from the published code in a fresh copy of the directory. All reproduced their logs, apart from run times and the line order of `logs/basic_search_n11_summaries.log`; the two runs with a time limit stop at the same point as before.
   - In the session, `grep` was a shell function based on ripgrep, which searches several files in parallel. So the order of the lines in the two `*_summaries.log` files is arbitrary. NOTE.md §11 says so.
   - The commands that were listed without a redirect are now listed as they were run, with the redirect. The listed command for `logs/replay_level6_S2.log` lacked the `sed` filter that removes the edge lists; it was added.
   - §11 now begins "Aus dem Experimentordner".
6. **Broken link.** `SHA256SUMS` was generated before the first publication and regenerated for the follow-up, after referee report 2 had been added. All local links resolve in both versions.
7. **Private or local paths.**
   - NOTE.md: the local path of the Lean statement was replaced by the package name, the file and the commit.
   - The opening of §11, which named the local working directory, became "Aus dem Experimentordner".
   - The two sentences about downloads and `lit/` now agree.
   - The quoted chat replies and workflow notes in `logs/DECISIONS.md` were kept at first, and the researcher was asked. At the researcher's request the verbatim quotations of the researcher's chat messages were then removed from the log (four places, replaced by neutral wording) and from finding 7 of report 1. The workflow notes stay.
8. **Run time is wall-clock time.** Adopted.
   - README: "ran in 12 parallel parts for about 2.8 hours; the recorded per-part run times (wall-clock) add up to 23.5 hours".
   - Page: "about 24 hours (wall-clock, summed over parallel parts)".
9. **Who chose the question.** Partly adopted.
   - The draft said that the researcher chose the question. The page now says that the researcher posed the question and set priorities and budgets, and that the AI chose the focus within it.
   - The suggestion that the AI chose the specific question was not adopted. The researcher's brief already stated the question in this form: non-edges unconstrained (the non-induced variant), with both finiteness and effective enumeration.
   - The decision-log entry of about 00:30 CET records the decision for this variant as the single question, and that the induced variant (GHT I/II) is not pursued. After referee report 2 the log got a dated addendum saying that the brief had already fixed the non-induced definition. The brief itself is not published.
10. **Mismatches inside the notes.**
    - a) Corrected to 2717 in NOTE.md §12.2. The decision log keeps the old figure, marked as corrected.
    - b) Before the first publication the sentence was corrected to say that the published run excludes candidates with accidental small relations, keeps none, and that a witness is missing. Later it was made precise: a first run with an earlier version of `code/w_lower.py` tested the three smallest candidates; they have repeated values, so they satisfy accidental small relations, and all close with 5. Its output is not in the repository. The published run excludes such candidates and finds none left in the search range.
    - c) NOTE.md now separates two kinds of lower bound. Lower bounds for the difficulty come from encodings: K₂,₃, F₇, A₅ (Theorem B) and two graphs on 8 vertices. Lower bounds for the level of this method come from the exact search over all derivations (§12.7, NOTE_An.md §6). The line saying that A₅ has only probes was corrected.
    - d) Corrected in NOTE.md §0 and §12.7: 314,555 graphs are certified by gluing (Z4: 255,866; Z5: 58,689) and the other 9,407 by the prover.
    - e) NOTE_An.md §0 was aligned with §3 (n ≥ 3) later. The argument that a basic graph other than K₃ is triangle-free and biconnected was added to NOTE.md §12.7 before the first publication.
11. **Minor wording.** Adopted.
    - "(Theorem 6, computer-assisted)" was added.
    - "Theorems 1, 2, 4 and 5 (there is no Theorem 3)".
    - The rediscovery sentence now says that the explicit link between S-unit graphs and S-prime graphs, and the translation of Thm 2′ to graphs, were not found in the literature.
    - The page says that the third-party texts were used to check the load-bearing statements.
    - The README starts with the AI-generation notice.

## After referee report 2

The referee read the corrections again ([referee_report_2.md](referee_report_2.md)). Its remaining points were handled as follows. These last changes were not read again by the referee.
- Section 2, item 10b: the response above now says which part came later.
- Section 2, item 6, and 3a: `SHA256SUMS` was regenerated after report 2 had been added; all local links resolve.
- Section 2, item 9: the response above now says what the decision log records, and the log has a dated addendum on the brief.
- Section 2, items 5 and 7: the reruns cover every run of the block "Fortsetzung 2 und A_n" in NOTE.md §11 except the 12-vertex search. That includes the graph searches and the time-limited runs, which the referee did not repeat (NOTE.md §11 gives the outcome). The researcher was asked about the quoted replies and had them removed (see item 7).
- 3b: the two workspace paths in `referee_report_1.md` and in item 7 above were replaced by placeholders, declared in the header of `referee_report_1.md`.
- 3c: the markdown link quoted in finding 6 of `referee_report_1.md` is now set in backticks (also declared there).
- 3d: the opening sentence of the block in NOTE.md §11 now names both runs that end at their time limits.
