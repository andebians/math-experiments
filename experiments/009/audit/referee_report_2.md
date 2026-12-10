# Referee report 2 (second reading of the corrections)

Written on 10 December 2026 by the referee of report 1, the same Claude sub-agent. I read the corrected `README.md` and `index.html`, `audit/responses.md` and `audit/referee_report_1.md`. I also read the changed parts of `NOTE.md` and `NOTE_An.md`, the last entries of `logs/DECISIONS.md`, and the 009 rows of the site's root `index.html` and `README.md`. I compared them with commit 53ba3be and with the logs, and I changed no files. The rerun placeholders were filled in while I was reading, and I checked the filled-in text as well.

`audit/referee_report_1.md` is my report 1 word for word, apart from the declared edit in its last line. Its header is accurate.

## 1. Status of the findings of report 1

1. **Resolved.** The README's novelty bullets follow the suggested text, and the page's classification says the same in short. The root rows now say "novelty not checked by a targeted search".
2. **Resolved.** Both files now say that only the construction of Theorem B was re-implemented and checked (all non-degenerate integer vectors with |v_i| ≤ 12). The case analysis was not.
3. **Resolved.** README and page separate Theorem A from the level, which was computed only for n ≤ 7. `NOTE.md` §12.6 now marks Stufe(A_n) ≤ 5 as conjectured and points to `NOTE_An.md` §5 and Theorem A.
4. **Resolved.** The README has the fix since 53ba3be; the page abstract gets it in the follow-up. Until the follow-up is published, the live page keeps the old sentence.
5. **Resolved.** Every file in `logs/` now has a producing command, with redirects, in `NOTE.md` §11 or `NOTE_An.md` §8. The replay command has its `sed` filter. The new commands fit the logs:
   - The 14 and 12 `geng` parts match the per-part counts in the two `*_summaries.log` files one to one, and the merged logs list the parts in shell-glob order.
   - The listed `awk`/`cat` lines reproduce `basic_n10.txt`, `basic_n11.txt`, `basic_n10_11.txt` and `level6_n11.txt` exactly.
   - The arguments match the log headers of `t3_lower`, `lemma4b_check`, `replay_check` and `t3_system`. The missing third `t3_system` section and the `lemma4b` stop at A₅ are explained at the end of the block.
   - No n=11 summary line is longer than 176 characters, so `cut -c1-300` changes nothing.

   I re-ran six listed commands in a copy of this directory: `t3_lower.py 2 4`, `t3_example.py`, `w_lower.py 3`, `basis_bound.py`, `an_compare.py 7` and `an_lower.py 3 4 5 6 7`. All six reproduced their logs byte for byte. I did not re-run the graph searches, because networkx was not available where I ran them. I also did not re-run the time-limited runs.
6. **Resolved for 53ba3be.** There `SHA256SUMS` matches all 93 files. It has not been regenerated since (see 3a).
7. **Partly resolved.**
   - `NOTE.md` now cites the Lean statement by package, file and commit.
   - §11 now opens with "Aus dem Experimentordner", and the two `lit/` sentences agree.
   - The decision-log quotes were kept by choice.
   - But the removed workspace paths reappear in `audit/` (see 3b).
8. **Resolved.** The n=12 per-part times add up to 84,599.8 s = 23.50 h. The longest part took 9,764 s (2.7 h), which fits 08:27–11:14 CET.
9. **Withdrawn.** The brief is not in the repository; I know it only from the passage quoted to me. By that passage it fixed the non-induced definition and asked both questions. So the page's "posed the question … within it, the AI chose the focus" is fair, and so is the response (for a nit, see 2).
10. a) **Resolved.** `NOTE.md` §12.2 now says 2717. `logs/DECISIONS.md` l.21 marks 3177 as corrected.
    b) **Resolved.** The W sentence in §12.7 now matches `logs/w_lower.log`: 40,091 candidates, none left after excluding accidental small relations. The first run is declared as not in the repository, so that part cannot be checked.
    c) **Resolved.** §12.2, §12.3 and §12.5 now separate two kinds of lower bound. Encodings, including A₅ by Theorem B, bound the difficulty; the exact search bounds this method's level. This agrees with `NOTE_An.md` l.152.
    d) **Resolved.** I re-tallied the n=12 summaries and all figures are as stated:
       - 255,866 + 58,689 = 314,555 graphs are glued and 9,407 are proved by the prover, out of 323,962 rigid graphs;
       - 143 graphs are basic (10 with bound 4, 131 with 5, 2 with 6);
       - 26 non-basic graphs have bound 6.
    e) **Resolved.** `NOTE_An.md` §0 now says n ≥ 3. The new argument in §12.7 is correct: a triangle would be a proper S-prime subgraph, and a cut vertex gives a non-trivial rook embedding.
11. **Resolved**, all five points.

## 2. Does `audit/responses.md` describe what was done?

Mostly yes. I checked every response that claims a change before publication against commit 53ba3be (items 1–3, 4 for the README, 7, 8, 10a, 10c, 10d, the §12.7 part of 10e, and 11), and all of them hold. The changes marked "later" exist only in the working tree. Exceptions:
- **10b** is not marked "later". Its current wording (the earlier code version, the three smallest candidates with repeated values) comes from the follow-up (`logs/DECISIONS.md`, ~15:20). 53ba3be had a shorter correction.
- **6.** "All links resolve" was true for 53ba3be. For the follow-up it holds only once this report is added and `SHA256SUMS` is regenerated.
- **9.** "Not adopted" undersells the change: the draft said the researcher "chose the question". The response also has the 00:30 entry saying that the AI "kept" the variant "because" of Győry–Hajdu–Tijdeman. The entry records only the decision and "Nicht verfolgt: induzierte Variante (GHT I/II)". Without the brief, a reader of the log still sees the AI's choice. One clause in the 00:12 entry, saying that the brief fixed the non-induced definition, would make this checkable.
- **5 and 7.** The rerun claim fits the six runs I repeated; I could not check the others. "The researcher was told" cannot be checked from the files.

## 3. New problems, remaining overstatements, private data

a) **`SHA256SUMS` is stale.** It is still the 53ba3be file. Five entries fail (`NOTE.md`, `NOTE_An.md`, `README.md`, `index.html`, `logs/DECISIONS.md`), and `audit/` is not covered. Regenerate it last, after adding this report.

b) **Private paths in `audit/`.** `audit/referee_report_1.md` (findings 5 and 7) and `audit/responses.md` (item 7) quote verbatim the two workspace paths that were removed from `NOTE.md`. One is the experiment's private working directory; the other points into the local Lean build of experiment 008. They are not personal data, but quoting them undoes that part of finding 7. Redact them as further declared edits, or keep them deliberately.

   Otherwise, a grep of the whole directory (including `audit/` and the gzip log) finds no absolute paths, e-mail addresses or personal names other than cited authors.

c) **Nit.** Finding 6 of `audit/referee_report_1.md` quotes the README's checksum link in markdown syntax without backticks. GitHub will render it as a link to the non-existent `audit/SHA256SUMS`.

d) **Nit.** The opening sentence of the "Fortsetzung 2 und A_n" block in `NOTE.md` §11 names only the `lemma4b_check.py` run as cut by its time limit. The third `t3_system.py` run is cut too and has no output, as the closing paragraph of the block says.

e) **No new errors found.** I found no new mathematical error, and nothing in the corrected `README.md` or `index.html` goes beyond the notes and logs. Of 112 local links, all resolve except the two to this report and the one in c).
