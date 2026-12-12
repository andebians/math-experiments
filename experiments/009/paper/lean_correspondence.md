# Lean correspondence for the manuscript

Internal audit, written 2026-12-12. It compares the statements of `main.tex` with two sources:

- the Lean development in `../checkpoint-2026-12-11/` (repository state `dc7cc26`, 21 files, 2770 lines);
- the audit file `lean/Audit.lean` (637 lines), written for the manuscript.

Statement numbers refer to the compiled manuscript (`main.pdf`). This document repeats Table 1 of the manuscript and adds the evidence behind each row.

**Naming.** All declarations live in the Lean namespace `Bridge`. As in the manuscript, `name (File)` denotes the declaration `Bridge.name` in `File.lean`. For example, `all_lengths (Main)` is the constant `Bridge.all_lengths` defined in `Main.lean`, and `#check @Bridge.all_lengths` prints its statement. `Bridge.lean` is also a file name, so `padding (Bridge)` means `Bridge.padding` in `Bridge.lean`.

## 1. Build and hygiene

The toolchain is Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The runs below used the arm64 macOS build. The development uses only the core library and `Std`: there is no Mathlib and no Lake project. `lean/lean-toolchain` pins `leanprover/lean4:v4.24.0`. With elan, run the scripts as `ELAN_TOOLCHAIN=leanprover/lean4:v4.24.0 sh lean/<script>`.

| Script (run from) | What it does | Result |
|---|---|---|
| `sh verify_lean.sh` (`checkpoint-2026-12-11/`) | historical script of the checkpoint, unchanged; builds the 21 modules inside the checkout | exit 0; the `#guard` checks of `Smoke.lean` pass |
| `sh lean/verify_audit.sh` (`paper/`) | token scan, then builds the 21 modules and `Audit.lean` in a fresh temporary directory and checks the axiom reports | exit 0, "all checks passed", about 10 s; summary line "axioms: 68 reports for 54 declarations; 4 declarations without axioms, …" |
| `sh lean/verify_arcs.sh` (`paper/`) | builds the 21 modules in a temporary directory, prints `arcs k` for 3 ≤ k ≤ 10 via `lean/ArcsDump.lean`, and compares the output with `checks/compare_arcs.py` | exit 0, "all edge lists agree", about 10 s |

Both scripts copy the files into a temporary directory and run the version check there, after changing into it. elan selects the toolchain per directory (through `ELAN_TOOLCHAIN` or a `lean-toolchain` file), so the version check and the build use the same toolchain. Both run Python with `-I -B`, so nothing is written into the source tree.

**What `verify_audit.sh` checks.**

1. It refuses any Lean version other than 4.24.0. The check runs in the build directory (see above).
2. It scans all 22 files, comments included, for the following whole words. None occurs.
   - Proof escapes: `sorry`, `admit`, `axiom`, `native_decide`, `native` (so `decide +native` is caught by the scan, not only by the axiom check), `reduceBool`, `ofReduceBool`.
   - Implementation overrides: `unsafe`, `extern`, `implemented_by`, `opaque`, `partial`.
   - Options and attributes: `set_option`, `attribute`, and the attribute syntax `@[`.
   - Notation and macros: `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`.
   - Code run at compile time: `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `eval`, `debug`.
3. It compiles with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. If compilation fails, it prints Lean's messages.
4. It counts the `#print axioms` lines in the sources and checks that Lean printed exactly that many reports. Each report may name only `propext`, `Classical.choice` and `Quot.sound`. It prints the number of reports, the number of distinct declarations reported, and how many of them use no axioms.

**Negative tests (2026-12-12).** Each modification below was made in a temporary copy. Each made `verify_audit.sh` exit with status 1 at the intended step, and the unmodified copy passed.

| Modification | Stopped by |
|---|---|
| `-- sorry` appended to `Audit.lean` as a comment | token scan |
| `@[simp] theorem …` appended | attribute scan |
| `#print axioms Bridge.rigid` inside a block comment | axiom count ("expected 69 axiom reports, found 68") |
| a theorem with an unused hypothesis | compilation (linter warning treated as error) |
| a theorem using an undeclared variable `x` | compilation (`autoImplicit` off) |
| `theorem … : False := by sorry` appended to the checkpoint's `Bridge.lean` | token scan |
| a fake `lean` that reports version 4.23.0 | version check |
| `theorem … := sorry` appended to `Audit.lean` (rerun after the round-2 changes) | token scan |
| `theorem … := by decide +native` appended to `Audit.lean` | token scan (`native`) |
| a theorem with a type error appended to `Audit.lean` | compilation; Lean's error message is printed |
| a `lean-toolchain` naming Lean 4.33.1 in the temporary directory, without `ELAN_TOOLCHAIN` | version check in the build directory (both scripts) |

Modified dumps fed to `compare_arcs.py` were all rejected (exit status 1):
- one edge changed: mismatch;
- two edges swapped: the ordered lists differ (the edge set still agrees with the closed form);
- one edge reversed: both comparisons fail;
- one edge replaced by a duplicate of another: both comparisons fail.

**Axiom reports.** The files contain 68 `#print axioms` commands for 54 distinct declarations. Fourteen declarations are reported twice, once in their own file and once in `Audit.lean`.

| Axioms | Declarations |
|---|---|
| none | `corner_lemma`, `sparse_prime`, `rigid`, `sparse_edge` |
| `propext` | `corner_read`, `sparse_irrefl` |
| `propext`, `Quot.sound` | `arcs_count`, `arcs_nodup`, `edge_formula`, `integrate`, `pad_closed`, `read_all`, `switch_count`, `switches_nodup`, `switches_ok`, `vertexList_nodup`, `vertex_count` |
| `propext`, `Classical.choice`, `Quot.sound` | the remaining 37 (see below) |

The 37 declarations in the last row are:
- **Main results:** `all_lengths`, `all_lengths_conventional`, `main_transfer`, `main_transfer_conventional`, `height_through`.
- **Rational and fixed versions:** `rational_equation_to_graph`, `rational_graph_to_equation`, `rational_equivalence`, `fixed_iff`, `fixed_transfers`.
- **Definitions and the graph:** `qunits_iff_admissible`, `supported_iff_smooth`, `sUnits_ok`, `qnear_iff`, `qminimal_iff`, `arcs_complete`, `sparse_asymm`, `vertexList_all`.
- **Lemmas:** `padding`, `placement`, `sparse_recovery`, `gap_balance`, `equation_balance`, `route_spec`, `route_balance`, `monochrome`, `equation_to_graph`, `graph_to_equation`, `unit_correct`, `term_correct`, `collision`, `height_equivalence`.
- **Further transfer theorems of the checkpoint:** `candidates`, `list_transfers`, `finite_transfers`, `exact_transfers`, `exact_S_unit_transfers`.

Every declaration in Table 1 of the manuscript has an axiom report. No declaration uses `sorryAx` or `Lean.ofReduceBool`.

**`Smoke.lean`.** Lean's interpreter evaluates its 18 `#guard` lines at build time: 13 apply the unit, term and graph tests to small inputs (4 `unitTest`, 3 `termTest`, 6 `graphTest`), and 5 check `(arcs k).length`. They are not proofs, and no theorem depends on them.

## 2. Statement by statement (Table 1 of the manuscript)

"Integer form" means that the Lean statement is about integer data. The integer core fixes a set of integers closed under negation, doubling and halving, and it replaces "a term of minimal 2-adic valuation" by "an odd term". The rational statements are obtained from it in `Rational.lean`, `Equivalence.lean` and `Fixed.lean` by clearing denominators.

| Manuscript | Lean | Lean statement (abridged) | Correspondence |
|---|---|---|---|
| Thm 1.2(a) | `height_through (Main)`; `main_transfer`, `main_transfer_conventional (Audit)` | `FixedBound S k β → QEqBound S j ((4^j*(4*β))^j)` for `2 ≤ j ≤ k` and `0 < β`, for any `S : QUnits` | exact for every admissible U, since (4^j·4β)^j = (4^{j+1}β)^j |
| Thm 1.2(b) | `rational_equation_to_graph (Equivalence)` with `fixed_iff (Fixed)`; `main_transfer`, `main_transfer_conventional (Audit)` | `QEqBound S k α → FixedBound S k ((4*α)^edgeCount k)` for `0 < α` | exact for every admissible U; `edgeCount k = M(k)` by `edge_formula` |
| Thm 1.2 for U_S, j = k | `fixed_transfers (Fixed)` | both directions for `sUnits S h` | exact; needs `2 ∈ S`, not primality |
| Cor 1.3 (i)⇔(ii) | `rational_equivalence (Equivalence)` with `fixed_iff (Fixed)` | `(∃ N > 0, QEqBound S k N) ↔ (∃ M > 0, QGraphBound S k M)` | exact |
| Cor 1.3 (i)⇒(iii) | `height_through (Main)` | as for Thm 1.2(a) | a bound for each j; (iii) itself is not stated |
| Cor 1.4 | `all_lengths (Main)`; `all_lengths_conventional (Audit)` | see §10.3 of the manuscript | exact; Φ_j and Ψ are `solveTerms` and `solveGraph` |
| admissible sets, U_S | `qunits_iff_admissible`, `supported_iff_smooth`, `sUnits_ok (Audit)`; `unit_correct (Smooth)` | `(∃ S : QUnits, S.ok = U) ↔` the four admissibility conditions; `Supported S q ↔ q ≠ 0 ∧` numerator and denominator are `S`-smooth (for a list of primes); `(sUnits S h).ok = Supported S`; `unitTest` decides `Supported` | exact |
| heights, nondegeneracy | `qnear_iff`, `qminimal_iff (Audit)` | `QNear T x y ↔ (x/y).num.natAbs ≤ T ∧ (x/y).den ≤ T` for `x, y ≠ 0`; `QMinimal xs ↔ xs.sum = 0 ∧` no nonempty proper sublist has sum 0 | nondegeneracy exact; heights: Lemma 2.1(iii) only |
| counts in Thm 1.1 | `vertexList_all`, `vertexList_nodup`, `vertex_count`, `edge_formula (Audit)`; `arcs_count (Arcs)` | a duplicate-free list of all vertices, of length `2^(k/2)+2^((k-1)/2)-1`; `(arcs k).length = edgeCount k`; `2*edgeCount k = 3*(N-1)` | exact; the edge count together with the next row |
| edges of G_k | `arcs_complete (Arcs)`; `arcs_nodup`, `sparse_irrefl`, `sparse_asymm (Audit)` | `(p,q) ∈ arcs k ↔ Sparse p q`; no duplicates; `Sparse` irreflexive and asymmetric | each edge occurs once, in one orientation; `Sparse` agrees with Defs 3.1/3.3 by inspection and by `verify_arcs.sh` (recursive description and closed form) |
| Lemma 3.2 | `switch_count`, `switches_ok (Arcs)`; `switches_nodup (Audit)`; `corner_read (Recovery)` | number, validity and distinctness of the switch edges; reading of corner values | (ii) in a weighted form |
| Lemma 3.5 | `route_spec (Routes)` | routes have `xs.length` edges | (i) is the definition of routes; (ii) only the number of edges; (iii) not formalized |
| Lemma 3.6 | `integrate (Routes)`; `monochrome (Converse)` | constant route sums integrate to a potential | (i) only for φ = w∘δf; (ii) inside the proof of `monochrome` |
| Lemma 4.1 | `corner_lemma (Corners)` | `Side xs f g ∧ Side xs g f` for `f, g` on `Mask xs` with `Separate f g`, if every `CornerStep` edge keeps a coordinate | exact, for every d ≥ 0 |
| Thm 4.2 | `sparse_prime (Corners)`; `rigid (Audit)` | `(∀ p q, f p = f q) ∨ (∀ p q, g p = g q)` for `X Y : Type` | exact, for every k |
| Lemma 5.2 | `padding (Bridge)`; `pad_closed (Recovery)` | odd head `u`; `Minimal (u :: pad u xs d)`; `Sep xs → Sep (pad u xs d)` | integer form, odd head |
| Lemma 5.4 | `placement (Bridge)`; `sparse_edge`, `read_all (Recovery)` | injectivity; closing-edge difference `u`; the edge differences are among the terms and lie in `U` | integer form, odd head; stated for the edges of W_k (Remark 3.8); terms up to sign |
| Lemmas 5.2 and 5.4 combined | `sparse_recovery (Recovery)` | the padded sum, placed into G_k | integer form, used for (a) |
| Lemma 6.1 | `gap_balance (Transfer)` | `GraphBound U k β`, `l.length ≤ k`, `Gap U (4^l.length*(4*β)) l`, `mass val l = 0` ⇒ `mass red l = 0` | integer form; κ_n = 4^{n+1}β |
| Lemma 7.1 | `equation_balance (Balance)` | `EqBound U k α`, `l.length ≤ k`, `Gap U (4*α) l`, `mass val l = 0` ⇒ `mass red l = 0` | integer form; constant 4α |
| proof of (b) | `route_balance`, `monochrome`, `equation_to_graph (Converse)` | route-cycle balance, monochromatic potentials, the transfer | integer form |

Two proved declarations are not used in the manuscript:
- `collision (Bridge)`, a variant of Case 2 of Lemma 6.1;
- `height_equivalence (Converse)`, an integer analogue of Cor 1.3 (i)⇔(ii).

Lemma 2.1(i)–(ii) are not stated in rational form. Their integer analogues are used in the proofs: `Near.symm`, `Near.mono`, `Near.trans`, `near_sign` and `near_factor` in `Bounds.lean`.

## 3. Definitions

**Admissible sets.** `QUnits` has the fields `ok`, `nz : ok q → q ≠ 0`, `neg : ok q → ok (-q)` and `two : ok (2*q) ↔ ok q`. `qunits_iff_admissible` shows that a predicate is the `ok` field of a `QUnits` exactly when it satisfies the four conditions of Definition 2.2: nonzero elements, `−U = U`, `2U ⊆ U` and `U/2 ⊆ U`.

**S-units.**
- `Supported S` is the inductive closure of `1` under negation and under multiplication and division by nonzero elements of `S`.
- `supported_iff_smooth` shows that, for a list of primes, these are the nonzero rationals whose reduced numerator and denominator are `S`-smooth. This is U_S.
- `sUnits S h` packages `Supported S` as a `QUnits`, using `h : 2 ∈ S` for the field `two`. `sUnits_ok` is the identity `(sUnits S h).ok = Supported S`.
- `Primes S` is needed only for `supported_iff_smooth` and for the decision procedure `unitTest`.

**Heights.** `QNear T x y` asks for nonzero integers `m, n` with `|m|, |n| ≤ T` and `m*x = n*y`. `qnear_iff` proves that, for nonzero `x, y`, this means H(x/y) ≤ T. (The manuscript writes the height parameter as T; the name of the bound variable in Lean is irrelevant.)

**Nondegeneracy.** `QMinimal xs` requires `xs.sum = 0` and that every vanishing sublist of `xs.tail` is empty. This is the criterion with i₀ = 1 in Section 2. It is about positions, not values, so repeated entries are handled correctly. `qminimal_iff` proves the usual formulation.

**Bounds.**
- `QEqBound S k N`: every nondegenerate zero sum of length `k` with terms in `S` has all pairs of terms `QNear N`.
- `QGraphBound S k N`: every injective `f : Vertex a b → Rat` with differences in `S` on all `Sparse` pairs has all pairs of edge differences `QNear N`. Here `a, b` are any lists of lengths ⌊k/2⌋ and ⌊(k−1)/2⌋.
- `FixedBound` is the same for the fixed vertex type `Nodes k`; `fixed_iff` shows that the two agree.
- `main_transfer_conventional` restates Theorem 1.2 with all of these unfolded:
  - heights become bounds on the reduced numerator and denominator;
  - nondegeneracy is stated via sublists;
  - realizations are injective maps `Nodes k → ℚ` with differences in `U` along `Sparse`.

**The graph.**
- `Vertex a b` is the subtype of `Mask a × Mask b` with one component empty, so the two arms share only the origin.
- `CornerStep` is the edge relation of D_d (Definition 3.1). An edge either changes the first coordinate, between the two bottoms or between the two tops of the layers, or it keeps the first coordinate and is an edge of D_{d−1} inside a layer.
- `Sparse` consists of the arm edges and the closing edge from `left` (the top of arm A) to `right` (the top of arm B).
- `A k` and `B k` have lengths ⌊k/2⌋ and ⌊(k−1)/2⌋.
- **Edge order and orientation of `arcs k`.** This is the order used by Ψ in Section 8:
  1. the closing edge, from `left` to `right`;
  2. the edges of arm A;
  3. the edges of arm B.

  Within an arm, `switches xs` lists the bottom switch edge, then the top switch edge (a single edge if `xs` has one coordinate), then the edges of layer 0 and then those of layer 1, recursively. Every arm edge goes from 0 to 1 in the coordinate it changes.
- `verify_arcs.sh` checks the set of edges, their order and their orientation for 3 ≤ k ≤ 10. It compares them with an implementation of the recursive Definitions 3.1 and 3.3 in `checks/graph_checks.py`, written independently of the Lean code. It also compares the edge set with a closed form that does not use the recursion: an edge of D_d changes one coordinate i from 0 to 1, and the coordinates after i are all 0 or all 1. At k = 10 there are 69 edges.

**Realizations and rows.**
- `normalized xs row` says that `row` is `xs` divided by one of its entries.
- `EqRow`, `GraphRow`, `EqInput` and `GraphInput` are the conditions of Corollary 1.4. Realizations are injective on all pairs of vertices, and the unit conditions apply only to edges.

**List procedures (Section 8).**
- `ratios L` is R(L), and `limit` is λ(L), with `cost q = |num q| + den q`. `palette T` is Pal(T), with `integers T` = [−T, T].
- `solveTerms (unitTest S) j L` filters `words (palette ((4^j*(4*λ))^j)) j` by `termTest`. So T_j = (4^{j+1}λ(L))^j.
- `solveGraph (unitTest S) k L` filters `words (palette ((4*λ)^edgeCount k)) M` by `graphTest`. So T_G = (4λ(L))^M.
- `termTest` checks that:
  - the length is right;
  - `1 ∈ l`;
  - all entries are units;
  - the sum is zero;
  - no nonempty set of positions in the tail has sum zero.
- `graphTest` reconstructs the arm potentials from the arm entries (`readGraph`, summing along the bottom switch edges from the origin). It then checks:
  - `1 ∈ l`;
  - all entries are units;
  - the differences reproduce `l`, which forces the closing-edge entry;
  - injectivity over `nodes k`.

Section 8 of the manuscript describes exactly these conditions.

## 4. What the formal theorems do and do not say

**Conditional statements.**
- The transfer theorems are implications between bound hypotheses. Nothing in the development proves that a bound holds for any particular admissible set.
- For U_S with 2 ∈ S, the bounds hold by the finiteness theorems of Evertse and of van der Poorten–Schlickewei. These theorems are not formalized.
- For U = ℚ^× no bound holds, and the implications are vacuous, as they should be.

**List hypotheses.**
- The hypotheses `GraphInput` and `EqInput` of `all_lengths` can be met by finite lists exactly when the corresponding finiteness statement holds. This is not formalized.
- The theorem converts a complete list for one problem into a complete list for the other. It does not produce either list. Φ_j and Ψ have never been run on a nontrivial list.

**The hypotheses are not vacuous.** For S = {2} and k = 3, the empty list satisfies neither `GraphInput` nor `EqInput`: (1, 1, −2) is a nondegenerate zero sum in U_{2}, and 0, 1, 2 is a U_{2}-realization of the triangle G_3.

**The conclusions are not trivial.** They characterize the output lists exactly (`↔`), and the filters are executable. `Smoke.lean` evaluates the row tests on small inputs, for example the realization `[1,1,2]` of the triangle and the zero sum `[1,1,-2]`.

## 5. Discrepancies and how they are handled

1. **Duplicate origin in `nodes k` (Decode).** The list contains the common origin twice. Only membership is used (`nodes_all` and the injectivity test), so nothing is affected. `vertexList (Audit)` is a duplicate-free vertex list.
2. **File names and the namespace.** `Bridge` is both a file and the namespace. The manuscript states the convention `name (File)`.
3. **Integer form.** Lemmas 3.5, 3.6, 5.2, 5.4, 6.1 and 7.1 are formalized for integers, and Table 1 says so. Only Theorem 1.2 and Corollaries 1.3 and 1.4 are claimed as formalized in rational form.
4. **Placement over W_k.** `placement` is stated for the edges of the graph W_k of Remark 3.8, which contains G_k. `sparse_edge` restricts it to G_k. Remark 3.8 states the placement in this form.
5. **Greater generality.** `corner_lemma` also holds for d = 0, and `sparse_prime` holds for arbitrary lists `a, b`. The constants β and α are natural numbers ≥ 1; the manuscript says that they are integers.
6. **Rook-rigidity and S-primeness.** Their equivalence (Remark 4.3) is not formalized. The formal statement is rook-rigidity itself, which is what the proof of Theorem 1.2(b) uses.

## 6. Not formalized

This list matches §10.4 of the manuscript.

- From Proposition 3.7(ii)–(iv): the small cases, triangles and bipartiteness, 2-connectedness, the series-parallel structure and the lengths of cycles.
- Lemma 3.5(iii), and the statement that every vertex lies on a route cycle.
- Lemma 2.1(i),(ii) for rationals (there are integer analogues).
- From Section 2: that the admissible sets are the unions of cosets of ⟨−1, 2⟩, that U_S is admissible only if 2 ∈ S, that δ(f) determines f up to a constant, and that normalizations agree up to an affine map.
- In Lemma 3.5(ii), that a route changes each coordinate once; Lemma 3.6(i) for general φ; the signs of the terms in Lemma 5.4.
- Lemma 4.4, Corollary 4.5, Proposition 4.7, and Remarks 4.3, 4.6 and 4.8.
- Remark 5.3, Proposition 7.4 and Remark 7.5.
- Example 6.3 and the examples of Section 9: Propositions 9.1 and 9.2, and the parity discussion. The search for k = 4 in Remark 8.1 is a script (`checks/k4_search.py`), not a formal proof.
- The sharper constants of Remarks 6.2 and 7.2, and Remark 8.1.
- The finiteness theorems quoted in the introduction, and the discussion of the literature.

Some of these were checked by computer instead (`checks/graph_checks.py`, `checks/arith_checks.py`):

| Property | Checked for |
|---|---|
| G_k two-terminal series-parallel with terminals o and ℓ (with negative controls K_4 and the Wheatstone bridge), no K_4 minor, 2-connected, route cycles span the cycle space | k ≤ 16 |
| rook-rigidity, via all edge 2-colourings | k ≤ 7 |
| the inequality of Proposition 4.7, for all subgraphs | k ≤ 7 |
| the cycle lengths of Proposition 3.7(iv) | k ≤ 9 |
| the arithmetic lemmas | random and exhaustive data |
| the heights of ratios of edge differences of U_{2}-realizations of G_4 (Remark 8.1) | all exponents up to 24 |

The rest rests on the hand proofs in the manuscript and on the cited literature.
