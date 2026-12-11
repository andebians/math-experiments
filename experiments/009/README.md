# Graphs with Finitely Many S-Unit Realisations: S-Prime Graphs and Effectivity (Working Notes)

The mathematical content was generated primarily by AI. It has not been independently reviewed by a human expert. Correctness and novelty claims remain provisional.

**Follow-up, 11 December 2026.** [Separate proof drafts and checks](checkpoint-2026-12-11/) address the A_n family, unbounded levels and exponential growth. The sharp exponent remains open. The summary below records the original study.

- **Research question.** Let S be a finite set of primes. A realisation of a finite connected graph G is an injective map x: V → ℚ such that x_u − x_v is an S-unit for every edge uv; non-edges are unconstrained. Realisations are identified up to x ↦ εx + β with ε an S-unit. Which graphs have only finitely many realisations for every S, and when can the realisations be computed effectively? Győry, Hajdu and Tijdeman treated the induced variant, in which non-edges must not be S-units ([part I](https://arxiv.org/abs/1408.5873), J. Combin. Theory Ser. A 127 (2014); [part II](https://doi.org/10.1007/s10474-016-0633-y), Acta Math. Hungar. 149 (2016)).
- **Result.**
  - G has finitely many realisations for every S exactly when it has no rook embedding, that is, when it is S-prime in the sense of Klavžar, Lipovec and Petkovšek (2002). Deciding this is coNP-complete (Hellmuth 2013).
  - Computing the realisations of K₂,₃ is equivalent to solving the general four-term S-unit equation. For the seven-vertex graph F₇ (= A₄) it is equivalent to the five-term equation, given bounds for three and four terms.
  - The *level* is the largest number of terms that a derivation from cycle equations needs, in the calculus of NOTE.md §12.1. Every S-prime graph on at most 9 vertices has level at most 5 (Theorem 6, computer-assisted), so its realisations are effectively computable when S has at most two primes (Baker, Vojta, Bajpai–Bennett).
  - On 11 vertices the prover's bound is 6 for five graphs. For two of them, explicit {2,3}-realisations show that the level is exactly 6; for the other three the exact level is unknown. No biconnected triangle-free graph on 12 vertices needs level 7.
  - Basic S-prime graphs: up to 9 vertices K₃, K₂,₃, F₇ and three graphs on 9 vertices; 3, 37 and 143 graphs on 10, 11 and 12 vertices.
  - Family A_n: block chains along a cycle basis of 4- and 5-cycles (Lemma 4′) give effective enumeration of the realisations from bounds for at most five terms, for every n (Theorem A). So the realisations of every A_n are effectively computable when S has at most two primes. This is not a statement about the level, which was computed only for n ≤ 7.
  - A₅ carries every non-degenerate solution of the five-term equation on one of its pentagons (Theorem B, computer-assisted). So computing its realisations is at least as hard as solving that equation.
- **Novelty and prior art.**
  - The finiteness criterion follows from Evertse and Győry, Acta Arith. 50 (1988), Thm 2′, and "rigid" is the known notion S-prime (Lamprey–Barnes 1981; Klavžar–Lipovec–Petkovšek 2002). This part is a rediscovery. Only the explicit link between S-unit graphs and S-prime graphs, and the translation of Thm 2′ to graphs, were not found in the literature.
  - The effectivity results of NOTE.md (Theorems 4–6, the levels, the lists of basic graphs) were not found in the literature that was read (NOTE.md §13). No targeted search for them was made, and the monograph of Evertse and Győry (2015) and Győry's earlier papers on graphs were not consulted.
  - The results on A_n (NOTE_An.md) came after that search and were not checked at all. The notes call the cycle-basis form of the block argument (Lemma 4′) standard and probably known; at most its use for A_n may be new.
- **Verification and limitations.**
  - Proved by hand in the notes: Theorems 1, 2, 4 and 5 (there is no Theorem 3), Lemmas 1–4, Lemma 4′ and Theorem A. Computer-assisted, in exact rational arithmetic: Theorem 6 (levels up to 9 vertices), the graph searches, the exact level-6 certificates and Theorem B.
  - Cross-checks: the prover's strategies were replayed on explicit realisations of selected graphs (NOTE.md §12.2 and §12.7), and the exact-level search was validated on K₂,₃ and F₇. For Theorem B the construction was re-implemented independently and checked on all non-degenerate integer vectors with |v_i| ≤ 12; the exact case analysis itself was not re-implemented (NOTE_An.md §8).
  - Nothing is formally verified, and no human expert has reviewed the work. A separate Claude instance checked this README and the page against the notes and logs; its two reports and the responses are in [audit/](audit/responses.md).
  - A level bound concerns one derivation calculus, not the difficulty of the problem. For three or more primes the four- and five-term equations are not known to be effectively solvable.
  - NOTE.md §13 records a possible gap in the proof of Thm 4.1(ii) in the preprint of part II of Győry–Hajdu–Tijdeman. The statement is not affected, and the journal version has not been compared.
  - The notes are in German; there is no English paper yet.
- **Reproduce.** From this directory with Python 3, networkx (for the scripts that import it) and `geng` from nauty. These quick checks need only Python, run in under a minute each and reproduce their logs exactly:
  - `python3 -B code/a5_encoding.py` (Theorem B) and `python3 -B code/a5_encoding_brute.py 12`;
  - `python3 -B code/check_constructions.py`;
  - `python3 -B code/exact_level_validate.py 3 && python3 -B code/level6_lower.py`.
  - All commands, with their log files, are listed in NOTE.md §11 and NOTE_An.md §8 as they were run. On 10 December 2026 every run of the block "Fortsetzung 2 und A_n" in NOTE.md §11 except the 12-vertex search was repeated from the published code: the 9-, 10- and 11-vertex searches with the derived lists, the level-6 replay, and the exact-level, A_n, T3, W and Lemma 4′ runs. All reproduced their logs, apart from run times and the line order of `logs/basic_search_n11_summaries.log`.
  - The 12-vertex search ran in 12 parallel parts for about 2.8 hours; the recorded per-part run times (wall-clock) add up to 23.5 hours.
- **Artifacts.** [Experiment page](index.html), [main notes](NOTE.md), [notes on A_n](NOTE_An.md), [decision log](logs/DECISIONS.md), [code](code/), [logs](logs/), [review of this summary](audit/responses.md), [checksums](SHA256SUMS).
  - Not included: extracted texts of third-party papers, and the per-part logs of the 11- and 12-vertex searches. Their merged logs are included, the 12-vertex one as `logs/basic_search_n12.log.gz`.
