# Math Experiments

Documentation of AI-assisted mathematical research experiments: what was asked, what was found, and how it was checked. Not independently reviewed by human experts.

Plain HTML, no build step. One directory per experiment under `experiments/`.

**Website:** [math-experiments.bernhard.im](https://math-experiments.bernhard.im/)

## Experiments

Each numbered directory contains the experiment's research note, verification status, and available reproducibility artifacts (code, data, or formal proofs).

| Experiment | Topic | Research status | Public record |
| --- | --- | --- | --- |
| [001](experiments/001/) | The Maximum Manhattan Length of Hamiltonian Paths in Multidimensional Grids | Formally verified; new in dimension four and higher according to the experiment; rediscovery in dimension three | [certxiv:2612.00055v4](https://certxiv.org/abs/certxiv:2612.00055v4) · AI score 86/100 (v4, 2026-12-19), TCB-0 |
| [002](experiments/002/) | Infinitely Many Squarefree Volumes with Nonunique Minimum-Surface Integral Boxes | New result; partly formally verified | [certxiv:2612.00057v4](https://certxiv.org/abs/certxiv:2612.00057v4) · AI score 86/100 (v4, 2026-12-22), TCB-0 |
| [003](experiments/003/) | Minimum Net-Saturated Graphs on Eight and Ten Vertices | Author-confirmed independent replication; no novelty claim | — |
| [004](experiments/004/) | Two Groups of Order 288 with Isomorphic Power-Map Digraphs but No Simultaneous Power-Preserving Bijection | New results; partly formally verified, minimality computer-assisted; original question previously answered with another example | [certxiv:2612.00056v4](https://certxiv.org/abs/certxiv:2612.00056v4) · AI score 81/100 (v4, 2026-12-22), TCB-0 |
| [005](experiments/005/) | Five Sages in a Row with Three Symbols | Unresolved; negative computational evidence | — |
| [006](experiments/006/) | Independent Domination versus Minimum Maximal Matching in Cubic Graphs | Rediscovery of prior art; reduction unresolved | — |
| [007](experiments/007/) | Height Bounds for Preimages of (x, y) → xⁿ + 3yⁿ from Explicit abc Inequalities | Height bounds and the first height outside the box formally verified in Lean, from OpenAI's Lean proof of effective abc (compiled and kernel-replayed here, not reviewed by a human); injectivity only through proofs released by others, which were read as statements and not built; low novelty | [certxiv:2612.00058v8](https://certxiv.org/abs/certxiv:2612.00058v8) · AI score 75/100 (v8, 2026-12-22), TCB-0 |
| [008](experiments/008/) | Rational Distances Between Two Planar Point Sets | Classification of the curves of genus at most one for at least eight anchors, sharpening a known theorem; an explicit example shows that seven anchors do not suffice; unconditional results for irrational squared distances; finiteness for eight anchors conditional on the Bombieri–Lang conjecture; written proofs, parts of the counting formally verified; not independently reviewed | [certxiv:2612.00060v8](https://certxiv.org/abs/certxiv:2612.00060v8) · AI score 81/100 (v8, 2026-12-25), TCB-2 |
| [009](experiments/009/) | Graphs with Finitely Many S-Unit Realisations: S-Prime Graphs and Effectivity (Working Notes) | Working notes; finiteness criterion known; effectivity results partly computer-assisted, novelty not checked by a targeted search; manuscript draft not recommended as a standalone paper, since its graph-theoretic part is known (Brešar 2004) | — |
| [010](experiments/010/) | Reconstructing power maps from exponent pairs. Separation, uniform commutation and a sharp bound at exponent 42 | At exponent 42, individual powers can agree while 98 pairs fail. Whether agreement for every pair implies simultaneous agreement remains open. Computational checks passed on certXiv (TCB-2). | [certxiv:2612.00066v3](https://certxiv.org/abs/certxiv:2612.00066v3) · AI score 79/100 (v3, 2026-12-22), TCB-2 |
| [011](experiments/011/) | [Affine classification of power maps in a family with elementary abelian Sylow subgroups](experiments/011/note.pdf) | Published as version 3 of the joint article (22 December 2026); partly formally verified. Affine classification, exact counts and formally verified asymptotics. [Joint paper and Lean replay](experiments/011-014/). | [certxiv:2612.00126v3](https://certxiv.org/abs/certxiv:2612.00126v3) · AI score 77/100 (v3, 2026-12-22), TCB-0 |
| [014](experiments/014/) | [Two power maps suffice for coprime split extensions with abelian kernel and complement](experiments/014/note.pdf) | Published as version 3 of the joint article (22 December 2026); partly formally verified. Two radical powers, sharp uniform branching and paths at exponent four. [Joint paper and Lean replay](experiments/011-014/). | [certxiv:2612.00126v3](https://certxiv.org/abs/certxiv:2612.00126v3) · AI score 77/100 (v3, 2026-12-22), TCB-0 |
| [015](experiments/015/) | [Sharp degree bounds for fields of squared distances in complete bipartite configurations](experiments/015/note.pdf) | Version 5 (29 December 2026). All six numbered theorems formally verified in Lean: degree bound with total realness and its converse, unboundedness for defects at least two, infinitely many quadratic and cubic fields with integer cross-distances, and a sharp degree bound of four from five planar points; literature search targeted; not independently reviewed by a human. [Lean](experiments/015/lean/). | [certxiv:2612.00138v5](https://certxiv.org/abs/certxiv:2612.00138v5) · AI score 90/100 (v5, 2026-12-29), TCB-0 |
| [016](experiments/016/) | [Sperner compression and flag-complex duality for power maps in finite groups](experiments/016/note.pdf) | Version 4 (29 December 2026). All four theorems formally verified in Lean. One bijection for about log₂ m explicit exponents forces a bijection for all exponents, for all finite groups with m prime divisors; abstract systems, not groups, show the limit of the method. Partly new; two of the four theorems restate or specialise earlier results. Literature search targeted; not independently reviewed by a human. [Lean](experiments/016/lean/). | [certxiv:2612.00214v3](https://certxiv.org/abs/certxiv:2612.00214v3) · AI score 86/100 (v3, 2026-12-29), TCB-0 |
| [017](experiments/017/) | [Curves of genus at most one on distance varieties: a formally verified classification](experiments/017/note.pdf) | Version 1 (1 January 2027). Theorem 1.2 of [008](experiments/008/) formally verified in Lean, for irreducible curves on the distance variety of at least eight points: existence of the smooth model, comparison of two definitions of the genus, and the classification itself. The theorem was known; the proof of one implication is partly new. Literature search limited; not independently reviewed by a human. [Lean](experiments/017/lean/). | [certxiv:2701.00006v1](https://certxiv.org/abs/certxiv:2701.00006v1) · v1, 2027-01-01; Lean replay and AI review pending |

## Additional notes

Short written arguments that accompany the experiments. They were produced with AI and have not been independently reviewed. The numbers 012 and 013 are not in use.

- [Classification of the marker family](MARKERS.md). 16 December 2026. Included in the joint article of 011 and 014.
- [A criterion using intersections of fixed subgroups](FIXED-INTERSECTIONS.md). 16 December 2026. Written proof, belongs to 014.
- [Two powers with a prescribed graph of mixed primes](MIXED-GRAPHS.md). 16 December 2026. Written proof, belongs to 011 and 014.
- [First height outside the small box](HEIGHT-THRESHOLD.md). 16 December 2026. Included in the article of 007 and proved there in Lean.
- [Colouring the graph of mixed prime pairs](experiments/004/mixed-primes.md). 12 December 2026. Addendum to 004.
- [One power for each prime](experiments/004/prime-powers.md). 12 December 2026. Addendum to 004.
- [Rotation families and the choice of exponents](experiments/004/rotation-family.md). 12 December 2026. Addendum to 004.
- [Reconstruction for separate twists](experiments/004/rotation-reconstruction.md). 12 December 2026. Addendum to 004.

## Publications and verification

The Public record column links published versions. A dash means no record is listed here. certXiv lists these works as journal articles.

Preprint publication, computational verification, formal verification, author confirmation of replication, and independent peer review are distinct. Research status is summarized from the individual experiments; see their documentation for exact hypotheses, verification scope, novelty assessments, and limitations.
