# Experiment 007 · Response to the v3 review

13 December 2026 · Revision 6 draft · [Manuscript](../../note.pdf) · [Lean commit da636db55556](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224)

## Which theorem is supported?

| Claim | Evidence | Limit |
| --- | --- | --- |
| Maximum-form abc at the original cutoff | [Bridge](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/Decode5OAI.lean#L80), [upstream theorem](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/oai/OAI/NumberTheory/ABC/Effective/Main.lean#L24) | Does not establish the smaller constants in hypothesis A. |
| Improved sufficient cutoffs | [Cutoffs](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/Cutoffs.lean#L8) | The least possible value remains unknown. |
| Two height branches | [Bound](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/Decode5OAI.lean#L455) | The radical branch is independent of the cutoff. Its exponent must be positive for a useful box. At n=6, level zero alone fails this test. |
| Nine-output decoder | [Function and soundness](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/Decode5/Decoder.lean), [completeness](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/Decode5OAI.lean#L559) | Odd n suffices for soundness. Completeness also needs 3K₀ < 2ⁿ, 2L+10 ≤ n and H < 2ᴸ. The earlier conditional proposition decode is different. |
| Eventual global injectivity | Written arguments in §9 | The formal-to-classical dictionary is explicit. A sufficiently small bound on C would be needed to recover the announced threshold by this route. The other route requires supplied height comparisons, bad primes and effective exceptional loci. |

## Why the cutoff changes

At positive levels the inequality before the old weakening step is already the next level's target. More generally η(j+2) ≤ 1 suffices when 0 < η < 1/2. For j = 0, η = 2/5 lowers the ceiling from 192000 to 160000. The new Lean proofs verify both inequalities and both strict comparisons without expanding the towers. The original decoder retains its published domain.

## Evidence by version

The 15 declaration records for 15fe6bb5db concern the earlier conditional results. The root build at 87a37b5f0a8a passed, but rev5 lacked Main.lean. The v3 candidate 2896fc7fd0eb bundled the effective abc closure. It is the parent of this revision. The three Python checks and the [historical author logs](https://github.com/andebians/experiment-007-lean/tree/87a37b5f0a8a919c267e7ca06941decd8bb69b48/rev5/logs/fresh_clone_final_2026-12-12) are separate evidence.

[Local build log](build.txt) · [Axiom and statement report](audit.txt) · [Regression checks](checks.txt) · [Test configuration](replay.lean)

Direct Git access was unavailable. The local run used Lean 4.34.1 with 8,908 prebuilt cache archives already on disk. The temporary Lake configuration omitted the Mathlib Git requirement and placed the cached libraries on the search path. Their correspondence to the manifest was not independently authenticated. The project proof sources were unchanged. The staged build first compiled Decode5, then Decode5OAI and the 569 bundled OAI modules, then Audit5 and Cutoffs. The final report contains 104 original project results, the upstream theorem and six cutoff results. Each reported dependency list is a subset of propext, Classical.choice and Quot.sound.

The first stage used the same temporary configuration with the two new default targets omitted. The commands `lake -f offline.lean build Decode5` and `lake -f offline.lean build` succeeded. The command `LEAN_NUM_THREADS=4 lake -f offline.lean env leanchecker Decode Decode5 Decode5OAI OAI` returned 0 with no diagnostics, covering the shared modules, the bridge and the 569-module closure. The second stage `lake -f replay.lean build` completed with 586 jobs. The separate `lake -f replay.lean env leanchecker -v Cutoffs Audit5` run replayed Audit5 and Cutoffs and returned exit code 0.

An additional concurrent verbose run on the project modules was cancelled under memory pressure. It supplied no evidence and did not interrupt the two successful checks. Run replays sequentially and limit Lean's thread count on machines with limited RAM.

Run the [clean checkout commands](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224#clean-checkout) for a networked build. Mathlib itself, the optional four-term closure and the upstream comparator were outside this run. The new result needs its own certXiv replay. No new tier or independent human review is claimed.

## Source identification

* [The abc conjecture, lines 124–136](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L124-L136) gives the six-level tower and least multiplier clause. The application uses [the Lean parameters](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5/oai/OAI/NumberTheory/ABC/Effective/Statement.lean#L32-L38) instead.
* [Vojta's conjecture and strong Bombieri–Lang, lines 252–280](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L280) specifies the height presentations and permits changing the exceptional set when prescribing the constant. Verifying the text of a statement does not verify its proof.
* The bibliography keeps one journal DOI per article for [Poonen](https://doi.org/10.4064/aa145-2-2) and [Voloch](https://doi.org/10.2140/obs.2020.4.1). Their preprint links were duplicate access routes. Unrelated automated title matches supply no evidence. The external indexing records were not edited. Other historical source checks retain their original qualifications.
