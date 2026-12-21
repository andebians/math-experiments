# Math Experiments

AI-assisted mathematical research experiments. Not independently reviewed by human experts.

Plain HTML, no build step. One directory per experiment under `experiments/`.

**Website:** [math-experiments.bernhard.im](https://math-experiments.bernhard.im/)

## Research priorities

### Proof drafts · 16 December 2026

Four AI-assisted proof drafts are available for independent review. The general question of whether agreement for every pair implies simultaneous agreement remains open.

- **011** · [Exact affine classification](MARKERS.md). Check the recovery of marker matchings. The orbit counts agree with Burnside’s formula.
- **014** · [Bounded intersection criterion](FIXED-INTERSECTIONS.md). Audit the extraction of a complement bijection and the example where singleton tests fail.
- **012 + 014** · [Mixed graphs and cancellation](MIXED-GRAPHS.md). Check why two powers suffice on these families even for arbitrarily large cliques.
- **007** · [First height outside the box](HEIGHT-THRESHOLD.md). Formalize the equality cases while retaining the separate level-one cutoff.

Next, seek a specialist review of 008 and finish the version audit for 001.

[Research priorities and reproducible checks](RESEARCH.md) — The 15 December 2026 assessment covers 001–014, including six versioned certXiv scores, the proposed marker extension for 011 and the threshold calculation for 007. Future reviews should check the current sources against this dated assessment before using its conclusions.

## Experiments

Each numbered directory contains the experiment's research note, verification status, and available reproducibility artifacts (code, data, or formal proofs).

| Experiment | Topic | Research status | Public record |
| --- | --- | --- | --- |
| [001](experiments/001/) | The Maximum Manhattan Length of Hamiltonian Paths in Multidimensional Grids | Formally verified; new in dimension four and higher according to the experiment; rediscovery in dimension three | [certxiv:2612.00055](https://certxiv.org/abs/certxiv:2612.00055/the-maximum-manhattan-length-of-hamiltonian-paths-in-multidimensional-grids) · AI score 89/100 (v3, 2026-12-15) |
| [002](experiments/002/) | Infinitely Many Squarefree Volumes with Nonunique Minimum-Surface Integral Boxes | New result; partly formally verified | [certxiv:2612.00057](https://certxiv.org/abs/certxiv:2612.00057/infinitely-many-squarefree-volumes-with-nonunique-minimum-surface-integral-boxes) · AI score 81/100 (v2, 2026-12-15) |
| [003](experiments/003/) | Minimum Net-Saturated Graphs on Eight and Ten Vertices | Author-confirmed independent replication; no novelty claim | — |
| [004](experiments/004/) | Two Groups of Order 288 with Isomorphic Power-Map Digraphs but No Simultaneous Power-Preserving Bijection | New results; partly formally verified, minimality computer-assisted; original question previously answered with another example | [certxiv:2612.00056](https://certxiv.org/abs/certxiv:2612.00056/two-groups-of-order-288-with-isomorphic-power-map-digraphs-but-no-simultaneous) · AI score 81/100 (v2, 2026-12-15) |
| [005](experiments/005/) | Five Sages in a Row with Three Symbols | Unresolved; negative computational evidence | — |
| [006](experiments/006/) | Independent Domination versus Minimum Maximal Matching in Cubic Graphs | Rediscovery of prior art; reduction unresolved | — |
| [007](experiments/007/) | Height Bounds for Preimages of (x, y) → xⁿ + 3yⁿ from a Formal Effective abc Theorem | Revision 5: height bounds formally verified without hypotheses, from OpenAI's Lean proof of effective abc (compiled and kernel-replayed here, not reviewed by a human); by a hand argument from two further Lean theorems of the release, injectivity for all odd n above a threshold that involves a constant the release does not give; the announced injectivity statement, with its explicit threshold, still assumed; low novelty. Revisions 2–4: formally verified relative to two unproved announced statements | [certxiv:2612.00058v5](https://certxiv.org/abs/certxiv:2612.00058v5) · AI score 61/100 (v5, 2026-12-15) (revision 5, TCB-0) |
| [008](experiments/008/) | Rational Distances Between Two Planar Point Sets | Sharpening of a known theorem; unconditional and conditional consequences; partial result for seven anchors, where eight cannot be lowered (example from a certXiv AI review); arithmetic upgrade conditional on the unrefereed OpenAI abc and Vojta manuscripts, and unconditional results for irrational squared distances (revision 10); partly formally verified | [certxiv:2612.00060v4](https://certxiv.org/abs/certxiv:2612.00060v4) · AI score 63/100 (v4, 2026-12-15) (revision 10), published 14 December 2026. All 12 Python checks passed at [a469d7968a](https://github.com/andebians/experiment-008/tree/a469d7968a4d5ec283e4cfc3bcb61fbd97ce565b) (TCB-2). |
| [009](experiments/009/) | Graphs with Finitely Many S-Unit Realisations: S-Prime Graphs and Effectivity (Working Notes) | Working notes; finiteness criterion known; effectivity results partly computer-assisted, novelty not checked by a targeted search; manuscript draft not recommended as a standalone paper, since its graph-theoretic part is known (Brešar 2004) | — |
| [010](experiments/010/) | Reconstructing power maps from exponent pairs. Separation, uniform commutation and a sharp bound at exponent 42 | At exponent 42, individual powers can agree while 98 pairs fail. Whether agreement for every pair implies simultaneous agreement remains open. Computational checks passed on certXiv (TCB-2). | [certxiv:2612.00066](https://certxiv.org/abs/certxiv:2612.00066/reconstructing-power-maps-from-exponent-pairs-separation-uniform-commutation-and) · AI score 79/100 (v1, 2026-12-15) |
| [011](experiments/011/) | [Affine classification of power maps in a family with elementary abelian Sylow subgroups](experiments/011/note.pdf) | Working draft 6. Affine classification, exact counts and formally verified asymptotics. [Joint paper and Lean replay](experiments/011-014/). | — |
| [014](experiments/014/) | [Two power maps suffice for coprime split extensions with abelian kernel and complement](experiments/014/note.pdf) | Working draft 6. Two radical powers, sharp uniform branching and paths at exponent four. [Joint paper and Lean replay](experiments/011-014/). | — |
| [015](experiments/015/) | [Sharp degree bounds for fields of squared distances in complete bipartite configurations](experiments/015/note.pdf) | Version 3, on certXiv as certxiv:2612.00138 (versions 1 and 2 TCB-0; Lean replay of version 3 pending). Degree bound and total realness (Theorem 1) and the converse (Theorem 2) formally verified in Lean, as are the planar case of Theorem 3 and the field of the hexagon example; literature search targeted; not independently reviewed by a human. [Lean](experiments/015/lean/). | — |

## Possible follow-up papers from Experiment 004

011 and 014 now have working drafts above. These two remaining topics are provisional. The arguments are already public as [addenda to 004](experiments/004/#research-addenda-12-december-2026). Before treating any of them as a separate paper, check the proofs independently, review the literature and identify the contribution beyond [004](https://certxiv.org/abs/certxiv:2612.00056) and [010](https://certxiv.org/abs/certxiv:2612.00066).

| Proposed experiment | Working topic | Question and starting point |
| --- | --- | --- |
| 012 | [Colouring the graph of mixed prime pairs](experiments/004/mixed-primes.md) | How many powers suffice for reconstruction? Develop the [one-power-per-prime bound](experiments/004/prime-powers.md) using graph colouring and investigate whether odd cycles can force a third power. |
| 013 | [Rotation families and the choice of exponents](experiments/004/rotation-family.md) | How many pairwise equivalence classes can share all individual power graphs? Study the family where powers 35 and 36 agree together but powers 2 and 3 separate the groups. Compare the [reconstruction theorem for separate twists](experiments/004/rotation-reconstruction.md). |

## Publications and verification

The Public record column links published versions. A dash means no record is listed here. certXiv lists these works as journal articles.

Preprint publication, computational verification, formal verification, author confirmation of replication, and independent peer review are distinct. Research status is summarized from the individual experiments; see their documentation for exact hypotheses, verification scope, novelty assessments, and limitations.
