# Referee report 1 (fact check of the first drafts of README.md and index.html)

Written on 10 December 2026 by a separate Claude instance, a sub-agent started for this check without the conversation history of the work. It was asked to check every factual claim of the drafts of `README.md` and `index.html` against `NOTE.md`, `NOTE_An.md`, the code and the logs, to look for private data, to change no files, and to report. The drafts it read were never published. Line numbers and SHA-256 prefixes below refer to those drafts and to the versions of the notes at that time, not to the published files. What was done about each finding is in [responses.md](responses.md).

The report is reproduced verbatim with these declared edits. A local directory path in the last line was replaced by [local scratch directory]. After referee report 2 (its points 3b and 3c), the two workspace paths it quotes from the notes (findings 5 and 7) were replaced by [working directory] and [path in the local Lean build of experiment 008], and the markdown link quoted in finding 6 was set in backticks, so that it is not rendered as a link. Later, at the researcher's request, the quotations of the researcher's chat messages in finding 7 were replaced by [quotations removed].

---

Referee report on experiment 009's README.md and index.html. I changed no files. I re-ran the four README "quick checks" read-only and their output matched the published logs exactly. Most numbers in the summaries are right. The main problems are a novelty caveat that is missing, two claims that say more than the notes, a reproducibility claim that is false, one broken link and a few private paths in NOTE.md. NOTE.md and DECISIONS.md changed while I was reading: the release time went from 11:45 to 14:40 CET. Everything below refers to the current versions (README sha256 81f855b2…, index 7743a56c…, NOTE 163c60bf…, NOTE_An fdd5f579…, DECISIONS 78cd91c2…).

## Findings, most important first

**1. The novelty statement leaves out the notes' own caveat on Lemma 4′ and the A_n results.** Both summaries have this problem.
- README: "The effectivity results were not found in the literature that was read (NOTE.md §13), but no targeted novelty search for them has been made." The index's "Classification" item has the same sentence.
- **What the notes say:**
  - NOTE_An.md §7 item 3 (l.161): the block decomposition with forced connectivity is "Standardtechnik"; the cycle-basis version (Lemma 4′, the key to Theorem A) is "naheliegend und vermutlich bekannt; das ist nicht geprüft". At most the application to A_n is new.
  - Lemma 4′ and Theorems A and B were written after 09:22 CET. The §13 search ran 01:03–01:25 CET, so it never covered them.
  - NOTE.md §2 (l.73): the monograph Evertse–Győry (2015) and Győry's graph papers 1980–2008 were not read. §13 (l.625): "CUP-Kapitel … nicht zugänglich".
- **Suggested:** "The effectivity results of NOTE.md (Theorems 4–6, levels, the lists of basic graphs) were not found in the literature that was read (NOTE.md §13). No targeted search was made, and Evertse–Győry (2015) and Győry's earlier papers on graphs were not consulted. The A_n results came after that search and were not checked at all. The notes call the cycle-basis form of the block argument (Lemma 4′) standard and probably known; at most its use for A_n may be new."
- Outside the two files: the site-level `../../index.html` describes 009 as "effectivity results new as far as checked". That is stronger than both the notes and these summaries.

**2. The Theorem B cross-check is overstated.**
- README: "…and Theorem B was re-implemented independently (NOTE_An.md §8)." The index says the same.
- **What was actually done:** `code/a5_encoding_brute.py` re-implements only the construction family F. It checks it by brute force on 103,050 non-degenerate integer vectors with |v_i| ≤ 12 (NOTE_An §8, l.174; the script's docstring). The exact hyperplane case analysis that proves Theorem B (`a5_encoding.py`) was not re-implemented. The other checks are finite samples: S={2,3} and S={2,3,5} with small exponents.
- **Suggested:** "…and the construction used in Theorem B was re-implemented independently and checked by brute force on all non-degenerate integer vectors with |v_i| ≤ 12 (NOTE_An.md §8)."

**3. "Five terms suffice" for A_n is not a statement about the level.**
- README: "For the family A_n five terms suffice for every n (Theorem A), so its realisations are effectively computable for every n when S has at most two primes." The index's abstract says the same.
- The README sentence comes right after the definition of "level", so readers will take it as "level(A_n) ≤ 5 for all n". The notes say that is not proved:
  - NOTE_An §5 (l.102): "Die Stufe nach 12.1 ist für allgemeines n … nicht bewiesen; gerechnet ist sie für n ≤ 7". §7 item 2 (l.160) says the same.
  - DECISIONS l.56: §0 point 5 was corrected for exactly this reason.
- Theorem A rests on Lemma 4′ (block chains along a cycle basis of 4- and 5-cycles, all coefficients 1).
- **Notes problem:** NOTE.md §12.6 (l.570) still says "Allgemein gilt Stufe(A_n) ≤ 5 für n ≥ 4", with the very argument NOTE_An §5 says fails in general. Fix this before publishing.
- **Suggested:** "For the family A_n, block chains along a cycle basis of 4- and 5-cycles (Lemma 4′) give effective enumeration from bounds for at most five terms, for every n (Theorem A). This is not the level of §12.1, which was computed only for n ≤ 7."

**4. "Two graphs have level exactly 6" is ambiguous.**
- README: "Level 6 occurs on 11 vertices; two graphs have level exactly 6."
- It can be read as "exactly two graphs have level 6". The notes say:
  - On 11 vertices the prover gives the upper bound 6 for five graphs (NOTE §0.8, §12.7; `logs/level6_n11.txt`).
  - The level is exactly 6 only for T3 = J???FAW`b{? and T3′ = J??E@_KBv`? (`logs/level6_lower.log` computes both).
  - For W and the two non-basic graphs the exact level is open. On 12 vertices 28 graphs (2 basic, 26 non-basic) have prover bound 6, and their exact level was not computed (l.617–618).
- **Suggested:** "On 11 vertices the prover's bound is 6 for five graphs; for two of them, explicit {2,3}-realisations show the level is exactly 6. For the rest the exact level is unknown."

**5. The reproducibility claim is false, and §11 still names a private directory.**
- README: "Every command with its log file is listed in NOTE.md §11 and NOTE_An.md §8."
- Not recorded in either file:
  - the commands for the 9-, 10- and 12-vertex searches (the README's own 12-vertex command appears nowhere in the notes; §11 has only the 11-vertex parts);
  - how the parts were merged and how `*_summaries.log` was produced;
  - the runs behind `t3_example.log`, `t3_lower_S2.log`, `t3_system.log` and `w_lower.log` (`t3_system.py` and `t3_lower.py` need arguments that are not recorded);
  - how `level6_n11.txt` and `basic_n10.txt` / `basic_n11.txt` / `basic_n10_11.txt` were made;
  - the second run (S={2,3}, box 1) inside `lemma4b_check.log`; the listed `lemma4b_check.py 2 4 3 4 5 6` produces only the S={2} lines.
- Several listed commands have no output redirect (replay level 6, `exact_level_validate`, `level6_lower`, `an_lower`, `basis_bound`, `lemma4b_check`, `an_compare`).
- NOTE.md §11 (l.323) begins "Aus `[working directory]`:", which contradicts the README's "From this directory" (see also 7).
- **Suggested:** either add the missing commands to §11, or write "Most commands are listed in NOTE.md §11 and NOTE_An.md §8; those for the 9-, 10- and 12-vertex searches and for the t3_*/w_lower logs are not."

**6. Broken link.** README "`[checksums](SHA256SUMS)`" and index `<a href="SHA256SUMS">` point to a file that does not exist in the directory. All 97 other links resolve. The code and logs lists match the directories exactly: 35 code files, 54 log files.

**7. Private or local paths in the published notes.** The repo's AGENTS.md requires a privacy review.
- NOTE.md l.244: "lokale Kopie `[path in the local Lean build of experiment 008]`, Commit cf33598". This is a path into the private workspace. Cite the public package and commit instead.
- NOTE.md l.323: "Aus `[working directory]`". Change to "Aus diesem Verzeichnis".
- Harmless but internal: l.347 "nur lokal unter `lit/`" and l.623 "Scratchpad der Sitzung". These two also contradict each other.
- DECISIONS.md quotes the user's chat replies word for word ([quotations removed]) and internal workflow ([quotations removed], certXiv/Mails). This is not personal data, but the user should decide whether to keep it.
- No e-mail addresses, absolute paths or personal names other than cited authors appear. Alpöge is cited; `andebians/math-experiments` is the target repo; `teal-sea/zeta-lab` is a cited third-party repo. A grep of code/ and logs/, including the .gz log, found nothing private.

**8. Run time is recorded as wall-clock time, not CPU time.**
- README: "The 12-vertex search took about 24 CPU-hours". Index: "About 25 CPU-hours, almost all of it for the 12-vertex search."
- `basic_search.py` measures time with `time.time()`, which is wall-clock. The 12 per-part times sum to 84,599.8 s = 23.5 h. The parts ran in parallel, 08:27–11:14 CET (about 2.8 h elapsed; NOTE l.611). All timed runs in logs/ sum to 23.9 h. The figure of 25 is not recorded anywhere.
- **Suggested:** "…ran in 12 parallel parts (about 2.8 h elapsed); the recorded per-part times (wall-clock) add up to 23.5 h" and "About 24 hours of recorded run time, almost all for the 12-vertex search."

**9. The index's claim that the human chose the question is not supported (I am unsure here).**
- Index: "The human researcher chose the question, priorities and budgets; the AI searched the literature, …"
- DECISIONS l.4 records the AI's own choice "~00:30 CET Entscheidung nach Literatur und Kontrollfällen: Einzelfrage = nicht-induzierte Variante". The user's initial prompt is not recorded.
- **Suggested:** "The human researcher set the topic, priorities and budgets; the AI chose the specific question (the non-induced variant, logs/DECISIONS.md), searched the literature, …"

**10. Mismatches inside the notes themselves.** These files are published with the summaries.
- a) NOTE.md §12.2 table (l.463) and DECISIONS l.21 say 3177 realisations for the S={2} replay of 12 graphs. `logs/replay_S2.log` sums to 2717.
- b) NOTE.md l.609: "W: Die kleinsten Kandidaten schließen schon mit 5 (`logs/w_lower.log`)". The log says "testing the 0 smallest", so no candidate was tested and the log does not support the sentence.
- c) NOTE.md l.469 and l.473 say lower bounds come only from encodings. l.537 lists A₅ (Theorem B) as a genuine lower bound, and l.538 then says A₅ has only probes. This contradicts NOTE_An l.114 and l.152 ("keine untere Schranke für die Termzahl") and the exact-level lower bounds in §12.7.
- d) NOTE.md l.37 and l.613 say "Der Beweiser schließt jeden/alle 323962 starren Graphen". In the logs, 314,555 graphs were certified by gluing certificates (Z4: 255,866, Z5: 58,689) and only 9,407 by the prover. The README wording is fine.
- e) Minor: NOTE_An §0 states Theorem A for n ≥ 4, §3 for n ≥ 3. The index's sentence "basic … is triangle-free and biconnected" is justified only in the docstring of `code/basic_search.py`, not in the notes.

**11. Minor wording.**
- Add "(Theorem 6, computer-assisted)" to the README result "Every S-prime graph on at most 9 vertices has level at most 5".
- "Theorems 1, 2, 4 and 5": the notes have no Theorem 3. Name the theorems, or say so.
- "This part is a rediscovery" leaves out NOTE l.12 and l.645: the explicit link between S-unit graphs and S-prime graphs, and the translation from EG 1988 Thm 2′, were not found in the literature.
- Index "used for line-by-line checks": the notes say only the ✓-marked, load-bearing statements were checked (§13; DECISIONS l.26).
- The README has no explicit "generated by AI" line; the index and the READMEs of 002 and 008 do.

## Checked and correct
- **Research question:** definitions match NOTE §1. The GHT I/II references match §2: JCTA 127 (2014) 314–335 and arXiv 1408.5873; AMH 149 (2016) 423–447 and the DOI.
- **Finiteness:** finite for every S ⇔ no rook embedding ⇔ S-prime (Satz 2, §13). coNP-complete (Hellmuth 2013, Thm 2.15). EG 1988 Acta Arith. 50, Thm 2′. Lamprey–Barnes 1981 and KLP 2002 as cited.
- **K₂,₃ and F₇:** K₂,₃ ⇔ four-term equation (Satz 4). F₇ = A₄ ⇔ five-term equation given 3- and 4-term bounds (Satz 5 and its addendum). I checked the addendum's realisation by hand.
- **Levels up to 9 vertices:** level ≤ 5 for all 188,938 rigid graphs (Satz 6; logs match the §12.3 table). Effective for |S| ≤ 2 (Satz 6(a)).
- **Levels on 11 and 12 vertices:** T3 and T3′ have exact level 6 (log). No level 7 among 12-vertex biconnected triangle-free graphs; none of the 323,962 rigid graphs has tag "?".
- **Search counts:** geng counts re-run: 3374, 35860, 524386.
- **Basic graphs:** K₃, K₂,₃, F₇ plus three on 9 vertices; 3, 37 and 143 on 10, 11 and 12 vertices (logs re-tallied).
- **A_n and Theorem B:** Theorem A and Corollary A as stated. Theorem B is computer-assisted and uses exact Fractions; the log shows 5710 nodes, 86 lines, all of class (1,1,1,1,−4).
- **Proof status:** the proved-by-hand / computer-assisted split matches the notes. No floating point is used in the proofs.
- **Cross-checks:** the replay cross-checks (§12.2, §12.7) and the exact-level validation (K₂,₃ all at level 4; F₇ maximum 5) are as stated.
- **Limitations:** "nothing formally verified", "one derivation calculus", "|S| ≥ 3 open" and the hedged GHT II Thm 4.1(ii) gap note all match §13.
- **Omitted files:** the third-party texts and per-part logs are excluded as stated.
- **Quick checks:** all ran in at most 11 s without networkx or geng and reproduced their logs exactly.

My re-run outputs are in [local scratch directory].
