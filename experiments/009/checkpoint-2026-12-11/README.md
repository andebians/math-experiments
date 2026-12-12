# Experiment 009 · Research checkpoint, 11 December 2026

These German working notes extend [the original notes](../NOTE.md) and [the A_n supplement](../NOTE_An.md). They are AI-generated proof drafts. The [Lean verification report](009_verified.md) identifies the formally verified results. Independent human review is pending. The original results and audit remain separate.

| Question | Draft result | Reproduction |
| --- | --- | --- |
| [What does A_n encode?](009_A_n.md) | For n ≥ 4 the five-term list suffices in both directions. The level is five. | [check_009.py](check_009.py) |
| [Which levels occur?](009_levels.md) | Two cubes joined at antipodes realise every level k ≥ 3. | [check_levels.py](check_levels.py) |
| [How many vertices does level k require?](009_growth.md) | A hypergraph lower bound and a three-arm upper bound give exponential growth. | [check_growth.py](check_growth.py) |
| [Is the exponent 1/2?](009_rank.md) | Conditional bounds using the rank of the cycle vectors. The general case is open. | [check_rank.py](check_rank.py) |

The level refers to the derivation rules in §12.1 of the original notes. The lower bounds do not establish hardness for arbitrary algorithms. The notes discuss related work on diagonalized Cartesian products and hypergraph colouring. A systematic priority search is pending.

Run from this directory with Python 3.10 or newer, using only the standard library. Keep assertions enabled.

```sh
python3 -B check_009.py
python3 -B check_levels.py
python3 -B check_growth.py
python3 -B check_rank.py
```

The first three checks cover explicit constructions and selected finite instances. The last check enumerates affine support patterns for three-arm examples through k = 8 and checks the counting recurrence. None certifies the general proofs.

## Further bounds, 12 December 2026

[Proportional coordinates](009_parallel.md) give a lower bound for arbitrary rank when the number of active classes on each nonzero simple cycle is sublinear in k. The general exponent remains open. Run [check_parallel.py](check_parallel.py) with `python3 -B check_parallel.py` for small exact tests.

[Wedges and two-terminal graphs](009_arms.md) reduce the upper bounds for levels 7 and 9 to 15 and 31 vertices. They also yield a sharp restricted minimum for separated arms with at least two active coordinates each, plus an asymptotically sharp leading factor at odd levels for rank one. Run [check_arms.py](check_arms.py) with `python3 -B check_arms.py`.

[Contraction and girth](009_girth.md) derive a Moore bound when cycles through singleton frames have few active non-singleton frames. The argument uses three cited graph theorems. Run [check_girth.py](check_girth.py) with `python3 -B check_girth.py` for small tests of the lift and the numerical inequalities.

[Comparable set differences](009_boolean.md) give a proposed exact minimum and two extremal forms for sufficiently large dimensions. This covers the one-active-coordinate exception for separated arms and the rank-one case with a singleton frame. The stability argument adapts ideas of Ellis and Sudakov. [check_boolean.py](check_boolean.py) checks the size formula in dimensions 2 through 6 with `python3 -B check_boolean.py`.

[Spanning subgraphs and sparse wedges](009_sparse.md) construct level k with N vertices and 2N−k edges, and prove a matching edge bound under propagation by opposite square edges. Run [check_sparse.py](check_sparse.py) with `python3 -B check_sparse.py` in this directory alongside check_arms.py.

[The rectangle corner lemma](009_corners.md) removes the square-propagation assumption from the construction, reducing the edge count to 3(N−1)/2 at unchanged order and level. Run [check_corners.py](check_corners.py) with `python3 -B check_corners.py` alongside check_arms.py.

[Matching cuts](009_matching.md) settle the edge count at the fixed order of the corner construction via a theorem of Bonsma, Farley and Proskurowski. Minimal order for unrestricted level k remains open.

[Exhaustive small cases](009_finite.md) extend the comparable-difference minimum through dimension eight. This establishes the 23- and 31-vertex minima at levels 8 and 9 for the specified arm and singleton rank-one classes. The note gives Python and C++ reproduction commands.

[Series and parallel composition](009_series.md) gives a proposed exact order N(k) for every level k ≥ 3 in the entire class of graphs without a K₄ minor. The lower bound only uses a colouring with a nonzero cycle and support at least k on each nonzero cycle.

[Two-terminal structure tests](009_series_tests.md) check the reduced form through nine vertices and give a criterion for iterated replacements of triangle edges through arbitrary depth, tested through eleven vertices. Run `python3 -B check_ab.py` and `python3 -B check_series.py`.

[Local grid projections](009_skeleton.md) prove k ≤ 2 log₂ n + t − 2 when a multigraph on t vertices is expanded by internally disjoint flat networks. The exponent is thus sharp for t = o(k), even with unrestricted minors and cycle image rank.

[Orientation codes](009_orientations.md) sharpen the split-colouring bound for proportionality classes of bounded size. Run [check_orientations.py](check_orientations.py) with `python3 -B check_orientations.py` for exact integer inequalities and path tests.

[Two fixed hitting sets](009_pinning.md) give the sharp asymptotic exponent when minimal nonzero cycle supports have subexponential intersection degree. The block version allows repeated pieces. Run [check_pinning.py](check_pinning.py) with `python3 -B check_pinning.py`.

[Arithmetic equivalence](009_bridge.md) reduces nondegenerate rational S-unit equations through length k to one fixed graph without a K₄ minor and conversely when 2 belongs to S. See [prior work and limitations](009_prior.md). Run [check_bridge.py](check_bridge.py) with `python3 -B check_bridge.py` for the bounded tests.

[Lean verification of the integer core](Bridge.lean) of the [arithmetic equivalence](009_bridge.md). Run `lean Bridge.lean` with Lean 4.24.0 and its bundled Std. After clearing denominators and choosing an odd closing term, `padding` preserves minimality and distinct subset sums, `placement` proves injectivity and the edge difference conditions on the full wedge given distinct subset sums, and `collision` finds a shorter minimal block linking a chosen residual term to a doubled term given the partition and equality. The file prints the axioms used. Later modules extend this initial snapshot to rational heights and exact lists. The graph extremal theorem remains outside the formalization.

[Lean reproduction and scope](009_lean.md) covers all three files. [Recovery.lean](Recovery.lean) adds the sparse edge and term recovery proof. [Corners.lean](Corners.lean) verifies the rectangle lemma and S-primality for the whole sparse family without axioms. Compile the modules in dependency order as described in the reproduction note.

[Bounds](Bounds.lean), [signed splitting](Split.lean) and [transfer](Transfer.lean) prove a quantitative graph-to-equation implication for integral representatives in Lean. After Bridge and Recovery, run `lean -o Bounds.olean Bounds.lean`, `lean -o Split.olean Split.lean` and `lean -o Transfer.olean Transfer.lean` with `LEAN_PATH=.`. For positive multiplicative graph bound N, the bound for ratios in a minimal k-term equation is (4^(k+1) N)^k. This improves the dependence on the logarithmic graph bound for large k. The unit predicate assumes nonzero terms and closure under negation, doubling and exact halving.

[Balance](Balance.lean), [routes](Routes.lean) and [converse](Converse.lean) complete both quantitative transfers for integer representatives. Compile Corners, Balance, Routes and Converse in this order after Transfer, using `lean -o NAME.olean NAME.lean` and `LEAN_PATH=.`. The graph bound from a positive equation bound N is (4N)^M, where M is the sparse edge count. See `Bridge.height_equivalence`.

[Rational normalization](Rational.lean), [two quantitative height bounds](Equivalence.lean) and [one fixed graph with explicit S-units](Fixed.lean) finish the rational height transfers. Compile Rational, Equivalence and Fixed after Converse. The main theorem is `Bridge.fixed_transfers` for every k ≥ 3 and every finite generator list containing 2. These results supersede the list of open formalization steps in the original three-file snapshot.

[Quotients](Palette.lean), [normalized rows](Rows.lean) and [explicit edge order](Arcs.lean) give finite candidate generators in both directions. Compile Palette, Rows and Arcs after Fixed. Theorem `Bridge.finite_transfers` proves coverage, not validity of every generated row. The input may use any one pivot per solution. The output bounds are for proofs of effectivity, not practical search sizes.

[Term checks](CheckTerms.lean), [graph decoding](Decode.lean), [row filters](Filters.lean) and [S-unit membership](Smooth.lean) prove exact list transfers for finite prime lists containing 2. [Smoke tests](Smoke.lean) include degenerate equations, invalid placements and edge counts. The earlier provisional enumeration counted both coincident switches in dimension one. The current order lists that edge once, and the corrected height bound uses the resulting M. Rebuild all modules from source.

[Main.lean](Main.lean) proves `Bridge.all_lengths` for every length from 2 through k using one fixed sparse graph. The converse requires only length k. Run `sh verify_lean.sh` with Lean 4.24.0 for a clean build and the smoke tests. The [verification report](009_verified.md) explains the exact hypotheses, the improved bound and the remaining open problems.

The [novelty audit](009_novelty.md) compares the fixed graph transfer with earlier finiteness theorems and cycle constructions. It includes two obstructions to simpler reductions and records the limits of the literature search.
