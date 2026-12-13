# Math Experiments

AI-assisted mathematical research experiments. Not independently reviewed by human experts.

Plain HTML, no build step. One directory per experiment under `experiments/`.

**Website:** [math-experiments.bernhard.im](https://math-experiments.bernhard.im/)

## Experiments

Each numbered directory contains the experiment's research note, verification status, and available reproducibility artifacts (code, data, or formal proofs).

| Experiment | Topic | Research status | Preprint |
| --- | --- | --- | --- |
| [001](experiments/001/) | The Maximum Manhattan Length of Hamiltonian Paths in Multidimensional Grids | Formally verified; new in dimension four and higher according to the experiment; rediscovery in dimension three | [certxiv:2612.00055](https://certxiv.org/abs/certxiv:2612.00055/the-maximum-manhattan-length-of-hamiltonian-paths-in-multidimensional-grids) |
| [002](experiments/002/) | Infinitely Many Squarefree Volumes with Nonunique Minimum-Surface Integral Boxes | New result; partly formally verified | [certxiv:2612.00057](https://certxiv.org/abs/certxiv:2612.00057/infinitely-many-squarefree-volumes-with-nonunique-minimum-surface-integral-boxes) |
| [003](experiments/003/) | Minimum Net-Saturated Graphs on Eight and Ten Vertices | Author-confirmed independent replication; no novelty claim | — |
| [004](experiments/004/) | Two Groups of Order 288 with Isomorphic Power-Map Digraphs but No Simultaneous Power-Preserving Bijection | New results; partly formally verified, minimality computer-assisted; original question previously answered with another example | [certxiv:2612.00056](https://certxiv.org/abs/certxiv:2612.00056/two-groups-of-order-288-with-isomorphic-power-map-digraphs-but-no-simultaneous) |
| [005](experiments/005/) | Five Sages in a Row with Three Symbols | Unresolved; negative computational evidence | — |
| [006](experiments/006/) | Independent Domination versus Minimum Maximal Matching in Cubic Graphs | Rediscovery of prior art; reduction unresolved | — |
| [007](experiments/007/) | Height Bounds for Preimages of (x, y) → xⁿ + 3yⁿ from a Formal Effective abc Theorem | Revision 5: height bounds formally verified without hypotheses, from OpenAI's Lean proof of effective abc (compiled and kernel-replayed here, not reviewed by a human); by a hand argument from two further Lean theorems of the release, injectivity for all odd n above a threshold that involves a constant the release does not give; the announced injectivity statement, with its explicit threshold, still assumed; low novelty. Revisions 2–4: formally verified relative to two unproved announced statements | [certxiv:2612.00058](https://certxiv.org/abs/certxiv:2612.00058/a-conditional-height-bound-for-preimages-of-x-y-x-n-3y-n) (revision 4) |
| [008](experiments/008/) | Rational Distances Between Two Planar Point Sets | Sharpening of a known theorem; unconditional and conditional consequences; partial result for seven anchors, where eight cannot be lowered (example from a certXiv AI review); arithmetic upgrade conditional on the unrefereed OpenAI abc and Vojta manuscripts, and unconditional results for irrational squared distances (revision 10); partly formally verified | [certxiv:2612.00060](https://certxiv.org/abs/certxiv:2612.00060/rational-distances-between-two-planar-point-sets) |
| [009](experiments/009/) | Graphs with Finitely Many S-Unit Realisations: S-Prime Graphs and Effectivity (Working Notes) | Working notes; finiteness criterion known; effectivity results partly computer-assisted, novelty not checked by a targeted search; manuscript draft not recommended as a standalone paper, since its graph-theoretic part is known (Brešar 2004) | — |
| [010](experiments/010/) | Reconstructing power maps from exponent pairs. Separation, uniform commutation and a sharp bound at exponent 42 | At exponent 42, individual powers can agree while 98 pairs fail. Whether agreement for every pair implies simultaneous agreement remains open. Computational checks passed on certXiv (TCB-2). | [certxiv:2612.00066](https://certxiv.org/abs/certxiv:2612.00066/reconstructing-power-maps-from-exponent-pairs-separation-uniform-commutation-and) |

## Publications and verification

The Preprint column links associated preprints across repositories (e.g. CertXiv and arXiv), using their full archive identifiers. A dash indicates that no associated preprint is listed here.

Preprint publication, computational verification, formal verification, author confirmation of replication, and independent peer review are distinct. Research status is summarized from the individual experiments; see their documentation for exact hypotheses, verification scope, novelty assessments, and limitations.
