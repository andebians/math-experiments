import PowerMaps.Defs
import PowerMaps.Q32
import PowerMaps.Family
import PowerMaps.Presentation
import PowerMaps.NotRelTwo
import PowerMaps.RelFive
import PowerMaps.Main
import PowerMaps.Audit

/-!
# PowerMaps

An explicit infinite family of pairs of finite groups `G m`, `H m` (order `32 m²`, `m ≥ 3` odd)
whose power-map digraphs `Γ_t` are isomorphic for every `t : ℤ` (relation `∼₅` of
arXiv:2609.20516) although no single bijection is compatible with all power maps (relation `∼₂`).

The labels T1–T4 used in the files refer to the four target statements: T1 the power formula
(`Grp.pow_eq`, `Q32.pow_four`, `Grp.pow_four_mul`), T2 `not_rel₂`, T3 `rel₅`, T4 `problem_6_1` and
the statement `main` for the whole family.

* `PowerMaps.Defs`: the relations `Rel₂`, `Rel₅` (copied from the formalisation of the paper in
  google-deepmind/formal-papers-2026) and the invariant `Psi` used for the separation;
* `PowerMaps.Q32`: the two groups `Q_G`, `Q_H` of order 32;
* `PowerMaps.Family`: the groups `G m`, `H m`, their order, the power formula (T1);
* `PowerMaps.Presentation`: sanity statements identifying the groups with the description by
  generators and relations (not used in the main proofs);
* `PowerMaps.NotRelTwo`: `not_rel₂` (T2);
* `PowerMaps.RelFive`: `rel₅` (T3);
* `PowerMaps.Main`: `main` and `problem_6_1` (T4);
* `PowerMaps.Audit`: statements and axioms of the main theorems.

Every statement is proved completely; the only axioms used are `propext`, `Classical.choice` and
`Quot.sound` (`PowerMaps.Audit`, checked by `verify.sh`).  The closed statements about the two
groups of order 32 are proved by kernel evaluation (`decide +kernel`); no compiler-backed
evaluation is used.  Not part of this development: the identification of `G 3`, `H 3` with
`SmallGroup(288,610)`, `SmallGroup(288,621)` (done with GAP).  To rebuild and re-check everything
run `./verify.sh` (see the header of that file).
-/
