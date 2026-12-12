# Proof audit for the paper on experiment 009

Internal audit, written 2026-12-12 while preparing `main.tex`. Revised after three rounds of simulated internal referee reports (`referee_reports.md`); the third round was a focused check by referee A. Remark 4.8, added after the third round, is audited below.

The audit covers the state of `andebians/math-experiments` at commit `dc7cc26`, directory `experiments/009/checkpoint-2026-12-11/`. All statements below were re-derived by hand for the manuscript. They were also checked against the Lean development, and partly by the independent scripts in `checks/`. Section, theorem and lemma numbers refer to the compiled manuscript `main.pdf`.

**Notation.** The research notes use C_d for the sparse half-cube family. The manuscript calls it D_d and reserves C_k for the k-cycle. The graph-side bound is β and the equation-side bound is α; the constant of Lemma 6.1 is κ_n = 4^{n+1}β. "Rook-rigid" is the manuscript's word for the S-prime graphs of Klavžar, Lipovec and Petkovšek (Remark 4.3).

## 1. Material audited

- **Notes:** `009_verified.md`, `009_bridge.md`, `009_corners.md`, `009_sparse.md`, `009_arms.md`, `009_series.md`, `009_levels.md`, `009_growth.md`, `009_rank.md`, `009_prior.md`, `009_novelty.md`, `009_lean.md` and `009_matching.md`. Also `NOTE.md` §13 (an earlier novelty check) and the experiment `README.md`.
- **Notes outside the scope of the manuscript.** These concern the extremal question (the smallest graph with the transfer property) and related constructions: `009_growth.md`, `009_rank.md`, `009_parallel.md`, `009_girth.md`, `009_orientations.md`, `009_pinning.md`, `009_skeleton.md`, `009_boolean.md`, `009_finite.md`, `009_A_n.md`, `009_series_tests.md` and `NOTE_An.md`. The manuscript mentions the extremal question only as Question 12.1 and does not use these notes.
- **Repository conventions:** `AGENTS.md`.
- **Lean:** all 21 modules of the checkpoint (2770 lines) and `verify_lean.sh`. Lean 4.24.0, core library and `Std` only.
- **New in this audit:**
  - `lean/Audit.lean`, `lean/verify_audit.sh`, `lean/ArcsDump.lean` and `lean/verify_arcs.sh` (see `lean_correspondence.md`);
  - `checks/graph_checks.py`, `checks/arith_checks.py` and `checks/compare_arcs.py`. These are standard-library Python, independent of the checkpoint scripts.

## 2. Dependency map

The manuscript's statements, their ingredients, and the Lean declarations that carry them (`name (File)` = `Bridge.name` in `File.lean`):

```
Thm 1.2(a)  graph bound => bounds for all lengths 2..k      height_through (Main)
  <- Lemma 6.1 (balancing with collisions)                   gap_balance (Transfer)
       <- Lemma 5.2 (dyadic splitting, 2-adic)                padding (Bridge), pad_closed (Recovery)
       <- Lemma 5.4 (placement into G_k)                      placement (Bridge), sparse_recovery (Recovery)
       <- collision split P, Q, W; two shorter sums           collision (Bridge), reduce_gap (Split)
       <- normalisation (minimal 2-adic valuation)            normalize_gap (Split)
  <- chain argument (component of position 1)                 chain_bound (Transfer)
Thm 1.2(b)  length-k bound => graph bound                   fixed_transfers (Fixed), main_transfer (Audit)
  <- Lemma 7.1 (balancing with vanishing subsums)            equation_balance (Balance)
       <- Lemma 5.2(a)                                        padding (Bridge)
  <- route cycles have length exactly k (Lemma 3.5)           route_balance (Converse), route_spec (Routes)
  <- Lemma 3.6 (constant route sums => potential)            integrate (Routes)
  <- Thm 4.2 (G_k is rook-rigid)                              sparse_prime (Corners), rigid (Audit)
       <- Lemma 4.1 (corner lemma for D_d)                    corner_lemma (Corners)
  <- chain argument over the M edges                          equation_to_graph (Converse)
Cor 1.4  exact lists in both directions                       all_lengths (Main)
  <- Thm 1.2, palettes of bounded height                      in_palette, from_palette (Palette), list_transfers
  <- exact filters                                            term_correct (CheckTerms), graph_correct (Filters)
  <- S-unit membership test                                   unit_correct (Smooth)
Prop 3.7(i)  N(k), M(k), each edge once                       vertex_count, edge_formula, arcs_nodup (Audit),
                                                              arcs_count (Arcs)
Prop 3.7(ii)-(iv)  triangles, bipartite, SP, cycle lengths    not formalized (hand proof + computer check)
Lemma 4.4, Cor 4.5, Prop 4.7  matching cuts, basic S-prime   not formalized (hand proof + computer check)
Remark 5.3, Prop 7.4, Remark 7.5  general statements          not formalized (hand proof)
Rational setting from integer setting                         Rational.lean, equation_lattices and
                                                              graph_lattices (Equivalence)
```

The Lean development works with lists of integers that have an odd entry. This is the rational formulation of the manuscript after clearing denominators and dividing by the largest power of 2 that divides all entries. `Rational.lean` and `Equivalence.lean` carry out this transfer formally, so nothing in the manuscript depends on it informally.

## 3. Definitions

| Notion | Manuscript | Lean | Verdict |
|---|---|---|---|
| S-units | group generated by −1 and S in ℚ^× | `Supported S` (inductive: 1, neg, times p, divided by p) | same set for a list of primes (`supported_iff_smooth`); `Primes S` is needed only for that lemma and for `unitTest` |
| admissible set | U ⊆ ℚ^×, −U = U, 2U = U | `QUnits` (`nz`, `neg`, `two : ok (2q) ↔ ok q`) | same (`qunits_iff_admissible`); U_S is admissible iff 2 ∈ S |
| zero sum | tuple (x_1, …, x_n) in U with sum 0 | list `xs`, `xs.sum = 0` | ordered tuples; repeated values allowed |
| nondegenerate | no nonempty proper set of positions with vanishing sum | `QMinimal`: sum 0, and every vanishing sublist of the tail is empty | equivalent (`qminimal_iff`; sublists select positions) |
| height ratio | x ≍_N y iff H(x/y) ≤ N | `QNear N x y`: m x = n y with 0 < \|m\|, \|n\| ≤ N | equivalent (`qnear_iff`) |
| normalization | divide by one entry | `normalized xs row` | all n normalizations are rows of the output |
| G_k | D_a and D_b glued at the bottoms, closing edge between the tops | `Vertex (A k) (B k)`, `Sparse` | same graph: by inspection, and by `verify_arcs.sh` for 3 ≤ k ≤ 10 |
| realization | injective f, difference in U on each edge | `FixedBound`, `GraphRow`: `inj`, `ok` on `Sparse` pairs | non-induced (non-edges unconstrained), as in the manuscript |
| edge list | each edge once, fixed orientation and order | `arcs k` | `arcs_complete`, `arcs_count`, `arcs_nodup`, `sparse_irrefl`, `sparse_asymm` |

Points checked explicitly:

- **Repeated terms.** Zero sums are tuples, so (1, 1, −2) has three positions. Nondegeneracy refers to positions, not values. `QMinimal` quantifies over sublists, which select positions, so the two agree.
- **Normalization.** Because G_k is connected, its edge-difference row determines a realization up to translation. Rows are taken up to a common factor y that ranges over the row's own entries. The output lists of `all_lengths` contain every normalization, one per position, and may contain repetitions.
- **Injectivity.** f must be injective on all pairs of vertices, not only on edges. Without this, the placement lemma would be trivial and Theorem 1.2(b) false: a map that is constant on blocks would split the colouring.
- **Induced vs non-induced.** Only edges are constrained. A realization is an embedding of G_k as a not necessarily induced subgraph of the difference graph of U on ℚ. The induced problem studied by Győry, Hajdu and Tijdeman is different, and the manuscript says so.

## 4. The graphs

- **Construction.**
  - D_1 = K_2.
  - D_d consists of two disjoint copies of D_{d−1} (first coordinate 0 or 1) together with two switch edges, one at the bottom and one at the top. Every edge flips exactly one coordinate from 0 to 1.
  - G_k is D_a ⊔ D_b with the bottoms identified (the origin o) and the tops ℓ and r joined by the closing edge.
  - Here a = ⌊k/2⌋ and b = ⌊(k−1)/2⌋, so a + b = k − 1 and a, b ≥ 1 for k ≥ 3.
- **Counts.**
  - e(D_d) = 3·2^{d−1} − 2.
  - Hence N = 2^a + 2^b − 1 and M = e(D_a) + e(D_b) + 1 = 3(N−1)/2.
  - Lean: `vertex_count`, `arcs_count`, `edge_formula`.
  - `graph_checks.py`: k ≤ 24.
- **Small cases.**
  - k = 3: the triangle (3 vertices, 3 edges).
  - k = 4: K_{2,3} (5, 6), with parts {o, ℓ} and {the two middle vertices of D_2, r}.
  - k = 5: two 4-cycles sharing the vertex o, plus the edge ℓr (7, 9). This graph is isomorphic to the graph A_4 of KLP (Remark 4.6); the isomorphism was checked by hand.
  - k = 6: D_3 (8 vertices, 10 edges) and D_2 glued at o, plus the closing edge (11, 15).
- **Parity (Prop 3.7(ii)).**
  - Arm edges join vertices of different parity of the number of ones.
  - The closing edge joins ℓ (a ones) to r (b ones). If k is even, then a = b + 1 and G_k is bipartite.
  - If k is odd, the route cycles have odd length k.
  - G_k is triangle-free for k ≥ 4, since ℓ and r have no common neighbour.
- **Series-parallel structure (Prop 3.7(iii)).**
  - D_d = (D_{d−1} · e) ∥ (e · D_{d−1}) with terminals 0^d and 1^d.
  - G_k = D_a ∥ (D_b · e) with terminals o and ℓ.
  - Tree-width ≤ 2 follows by the bag construction in the proof, hence there is no K_4 minor.
  - Not formalized. Checked by two-terminal series-parallel reduction for D_d (d ≤ 10) and for G_k with terminals o and ℓ (3 ≤ k ≤ 16), with K_4 and the Wheatstone bridge as negative controls, and by K_4-minor-free reduction for G_k (k ≤ 16). In the first revision the script tested the two-terminal property only for the arms (simulated referee B, round 2).
- **Cycle lengths (Prop 3.7(iv)), added during the revision.**
  - Every bottom–top path of D_d has exactly d edges, because it uses exactly one switch edge. Since it changes every coordinate an odd number of times, it changes each coordinate exactly once, from 0 to 1, so it is a route. Hence the cycles of G_k through the closing edge are exactly the route cycles. For even k, arm A also contains cycles of length 2a = k that are not route cycles (two internally disjoint routes through the two switch edges). The manuscript states this since the second revision (simulated referee B, round 2).
  - Every cycle of D_d has at most 2d edges.
  - Every cycle of G_k has at most k edges: either it lies in one arm and has ≤ 2a ≤ k edges, or it uses the closing edge and has exactly a + b + 1 = k edges.
  - Re-derived by hand. `graph_checks.longest_cycle` gives exactly k for 3 ≤ k ≤ 9.
- **Hypercube vs sparse graph.**
  - Some notes also use W_k, which is built from the full cubes Q_a and Q_b. G_k is a spanning subgraph of W_k.
  - All theorems of the manuscript concern G_k.
  - In Lean, `placement` is stated for the edges of W_k and restricted to G_k by `sparse_edge`. Remark 3.8 says this.
- **Rook-rigidity (Lemma 4.1, Thm 4.2).**
  - Re-proved by hand. The generic case forces both switch edges to have the same direction.
  - Formal versions: `corner_lemma` and `sparse_prime`, neither of which uses any axiom.
  - Independent brute-force check over all edge 2-colourings for k ≤ 7 (2^21 colourings for k = 7).

## 5. Direction (a): graph bound ⇒ all lengths 2..k

Re-derived proof (manuscript §6):

1. **Normalize.** Take a term u of minimal 2-adic valuation and put it first.
2. **Collision-free tail.**
   - Suppose the tail has distinct subset sums. Split the sum to length exactly k with u/2, …, u/2^d, u/2^d, where d = k − n.
   - Lemma 5.2(b) keeps the tail collision-free. Then place the result into G_k (Lemma 5.4).
   - Every entry is now, up to sign, an edge difference. So every x_i is β-related to u/2 or to u, hence 2β-related to u.
   - Consequently a closed colour class is empty or everything.
3. **Collision.**
   - Otherwise the tail contains disjoint P, Q with Σ_P = Σ_Q and Q nonempty; W is the rest and contains u.
   - The two zero sums (x_P, −x_Q) and (2x_P, x_W) are strictly shorter. Their terms lie in U, which needs −U = U and 2U = U. They inherit closedness, with a constant smaller by a factor 2.
   - By induction their red sums vanish:
     - r_1 = Σ_{P,red} − Σ_{Q,red} = 0;
     - r_2 = 2Σ_{P,red} + Σ_{W,red} = 0.
   - The red sum of x is Σ_{P,red} + Σ_{Q,red} + Σ_{W,red} = r_2 − r_1 = 0.
4. **Chain.** The ≍_κ-component of position 1 is closed and has vanishing sum, so by nondegeneracy it is everything. Chains have length ≤ j − 1.

**Uses of 2 ∈ S, i.e. of 2U = U.**
- Halving in the split (step 2).
- Doubling in (2x_P, x_W) (step 3).
- Normalizing to minimal valuation (step 1) only chooses an element and needs no membership.

**Uses of −U = U.** The sum (x_P, −x_Q), and the signs of edge differences.

**Why one graph suffices for every j ≤ k.** Every list of length n ≤ k is padded to length k by dyadic splitting before it is placed. The collision recursion only shortens lists. Nothing in the argument depends on the length beyond n ≤ k.

**Where nondegeneracy is used.** Only in the chain step. The balancing lemma holds for arbitrary zero sums, and this is what makes the collision recursion possible: the two derived sums need not be nondegenerate.

**Example 6.3.**
- The sum (1, 1, 1, 1, −4) with S = {2} is nondegenerate.
- Every choice of head leaves a tail with a collision.
- With i_0 = 1, P = {2}, Q = {3}, the derived sums are (x_2, −x_3) and (2x_2, x_1, x_4, x_5), as stated.
- Checked by hand and in `arith_checks.py`.

## 6. Direction (b): length-k bound ⇒ graph bound

Re-derived proof (manuscript §7):

1. **Lemma 7.1.** Any zero sum of length n ≤ k whose colouring is closed under ≍_{4α} has vanishing red sum.
   - If the tail has a nonempty vanishing subsum, split x into two zero sums and use induction.
   - Otherwise the sum is nondegenerate. Splitting it to length exactly k keeps it nondegenerate (Lemma 5.2(a)), so the hypothesis applies and the sum is monochromatic.
2. **Route cycles.**
   - For routes r_A in D_a and r_B in D_b, the cycle r_A + closing edge − r_B has exactly a + 1 + b = k edges.
   - Its signed edge differences form a zero sum of length k.
3. **Potential.**
   - The red part ρ has vanishing sum on every route cycle, so route sums are constant on each arm.
   - Lemma 3.6 then integrates ρ to a potential g. In D_d the integration goes layer by layer through the two switch edges.
4. **Rook-rigidity.**
   - The map p ↦ (g(p), f(p) − g(p)) is injective because f is.
   - Red edges keep the second coordinate, and blue edges keep the first.
   - By Theorem 4.2, one colour class is empty.
5. **Chain** over the M edges.

Lemma 3.6 does not need the fact that the route cycles span the cycle space; that fact follows from it. It was nevertheless checked for k ≤ 16 and d ≤ 10.

## 7. Results added during the revision

All of these were re-derived by hand line by line. None is formalized, and the manuscript says so in §10.4.

| Statement | Content | Audit |
|---|---|---|
| Prop 3.7(iv) | bottom–top paths of D_d are routes; cycles of G_k have length ≤ k; the cycles through the closing edge are the route cycles | see §4 above; computer check for k ≤ 9 |
| Lemma 4.4 | a rook-rigid graph with ≥ 3 vertices has no matching cut | see below |
| Cor 4.5 | G_k has no matching cut | Thm 4.2 and Lemma 4.4; computer check for k ≤ 6 |
| Remark 4.6 | sparsity (the Farley–Proskurowski bound), bowtie, A_n, A_4 ≅ G_5 | see below |
| Prop 4.7 | every proper subgraph H with an edge has \|E(H)\| ≤ 3\|V(H)\|/2 − 2 < 3(\|V(H)\|−1)/2; G_k is basic S-prime | see below; computer check for k ≤ 7 |
| Remark 4.8 | for k ≥ 4, G_k is basic S-prime by Brešar 2004, Thm 4.1 and Prop 2.4 | see below |
| Remark 5.3 | a bound α for length k gives 2α for all lengths 2 ≤ j ≤ k, without a graph | see below |
| Prop 7.4 | (a) rook-rigid G with cycles of length ≤ c gives the bound α^{M−1}; (b) non-rook-rigid G has realizations of unbounded height | see below |
| Remark 7.5 | qualitative equivalence (finitely many U_S-realizations for every S ⇔ rook-rigid); follows from EG 1988, Thm 2′; one direction implicit in the proof of GHT 2016, Thm 5.1 | see below; attribution, not a claim of novelty |
| Remark 8.1 | S = {2}: the sharp bound 2^{n−2}, α = 2^{k−2}, the bound (2^{k−2})^{M−1} via Prop 7.4(a); for k = 4 the true maximum height is 4 | see below; computer search for k = 4 |
| Question 12.1 | a graph with the property of Theorem 1.2 is rook-rigid and has ≥ 3(\|V\|−1)/2 edges | Prop 7.4(b) with the finiteness theorem, Lemma 4.4, Remark 4.6 |

**Lemma 4.4.**
- Let V_1 ⊔ V_2 be a matching cut. Map:
  - v ∈ V_1 to (v, 1);
  - a matched v ∈ V_2 to (partner, 2);
  - an unmatched v ∈ V_2 to (v, 2).
- This map is injective. Edges inside a part keep the second coordinate, and matching edges keep the first.
- The second coordinate is not constant.
- Suppose the first coordinate is constant. Then |V_1| = 1, every vertex of V_2 is matched to that vertex, and so |V_2| = 1: the graph has only two vertices.
- K_2 shows that the hypothesis "≥ 3 vertices" is needed. KLP's Cor. 2 is stated for connected graphs and derived from their Thm 1, which assumes at least three vertices. The manuscript says so in neutral words and does not assume connectivity.

**Remark 4.6.**
- N(k) is odd, so ⌈3(N−1)/2⌉ = M(k).
- The bowtie has 5 vertices, 6 edges and no matching cut (every cut splits a triangle). It has a cut vertex, so it is not rook-rigid.
- A_n has 2n − 1 vertices and 3n − 3 edges.
- A_3 ≅ K_{2,3}.
- The stated map A_4 → G_5 sends all 9 edges to edges.
- For k ≥ 6 the maximum degree of G_k is k − 1 (at o), while A_n has a vertex of degree n = 2^{a−1} + 2^{b−1} > k − 1.

**Prop 4.7.**
- Let φ(H) = 2e − 3v + 3. Then φ(K_1) = 0, φ(K_2) = −1 and φ(G_k) = 0.
- φ is additive under gluing at one vertex, gains +3 under gluing at two vertices, and loses 3 under disjoint union.
- Step 1 (subgraphs of D_d spanned by terminal paths) uses the switch-edge decomposition.
- Step 2 (2-connected subgraphs of D_d) uses that any two edges of a 2-connected graph lie on a common cycle.
- Step 3 handles 2-connected subgraphs of G_k via the separation {o, ℓ}.
- Step 4 works through the blocks of H.
- φ(H) ≤ −1 gives e ≤ 3v/2 − 2 < 3(v−1)/2. The proposition now states the first inequality as well.
- The identities for φ are now stated for H = H_1 ∪ H_2 with no common edge and exactly one, two or no common vertices, which is how they are used.
- Then the Farley–Proskurowski bound gives a matching cut, and Lemma 4.4 shows that H is not rook-rigid. Edgeless graphs with ≥ 2 vertices have the empty matching cut.
- `graph_checks.proper_subgraph_bound` confirms max φ = −1 over all proper subgraphs with an edge, for 3 ≤ k ≤ 7. For k = 5, 6 a brute force over all edge subsets agrees.

**Remark 4.8** (added after round 3; derivation from Brešar 2004, checked against the full text).
- Used from Brešar 2004: P_3 with end vertices u, v is basic weakly u,v-critical (Fig. 1, and §5 lists it among the simple ones); Thm 4.1 (a pendant vertex w at v turns a basic u,v-critical graph into a basic weakly u,w-critical one, and conversely); Prop 2.4(ii) (two basic weakly u,v-critical graphs identified at u, v give a basic u,v-critical graph) and Prop 2.4(iii) (three give a basic S-prime graph). Both notions are symmetric in u and v. Prop 2.4(i) restates Prop 2.3, which is proved; for (ii) the proof is indicated as similar, and (iii) is derived from (i) and (ii).
- Arms: for d ≥ 2, D_d is the identification at s, t of L_0 + t′t and L_1 + ss′. These share exactly s and t, and their edge sets partition E(D_d), because the switch edges ss′ and t′t are the only edges between the layers. L_0 ≅ D_{d−1} has bottom s and top t′, and L_1 has bottom s′ and top t. For d = 2 both pieces are paths of length 2. For d ≥ 3, by induction and Thm 4.1, both pieces are basic weakly s,t-critical. So D_d is basic s,t-critical by Prop 2.4(ii).
- G_k, k ≥ 4 (a ≥ 2): the identification at o, ℓ of the two pieces of arm A and of B + rℓ. The three pieces pairwise share exactly o and ℓ, and their edge sets partition E(G_k). B + rℓ is basic weakly o,ℓ-critical by Thm 4.1 if b ≥ 2, and is the path o, r, ℓ if b = 1. Prop 2.4(iii) gives basic S-prime.
- Edge count: by induction, the operations give weakly critical graphs with (3n − 5)/2 edges, critical graphs with (3n − 4)/2 edges, and S-prime graphs with (3n − 3)/2 edges. Check: P_3 has (9 − 5)/2 = 2 edges; a pendant edge maps (3n − 4)/2 to (3(n + 1) − 5)/2; two weakly pieces give (3(n + 2) − 10)/2 = (3n − 4)/2; three give (3(n + 4) − 15)/2 = (3n − 3)/2.

**Remark 5.3.**
- Take a term of minimal valuation of a nondegenerate sum of length j and split it to length k. By Lemma 5.2(a) the result is nondegenerate.
- Its terms include every other x_i and u/2 or u.
- So the other x_i are pairwise α-related, and each is 2α-related to u.

**Prop 7.4.**
- (a) The balancing statement by induction on the length, using only nondegenerate sums of length ≤ c. Then integrate along a spanning tree, apply rook-rigidity, and finish with a chain over ≤ M − 1 edges.
- (b) Relabel the values of each coordinate of a non-collinear rook embedding injectively by {0, …, N−1} and put f_m = π_1 + 2^m π_2.
  - f_m is injective for 2^m ≥ N, since |π_1(q) − π_1(p)| ≤ N − 1 < 2^m. (The first revision required 2^m ≥ 2N, which is more than needed.)
  - The differences are integers of absolute value < N, or 2^m times such integers.
  - N ≥ 3 because connected graphs with ≤ 2 vertices are rook-rigid; hence 2 ∈ S, and all differences are S-units.
  - The quotient of a vertical by a horizontal difference has height ≥ 2^m/(N−1).

**Remark 7.5.**
- *Qualitative statement.* For U_S, Prop 7.4(a) applies with some α for every c (finiteness theorem). Bounded heights leave finitely many normalizations, and a normalization determines a realization of a connected graph up to x ↦ ux + a (u ∈ U_S, a ∈ ℚ). With Prop 7.4(b): a connected graph has finitely many U_S-realizations up to these maps for every S if and only if it is rook-rigid.
- *Translation to EG 1988, Thm 2′.* Checked against the published text.
  - Theorem 2′ there: for a decomposable form F, a maximal set 𝓛₀ of pairwise independent linear factors, a finite set 𝓛 ⊇ 𝓛₀ of pairwise independent forms, and m ≥ 2, condition (2′.1) is equivalent to (2′.2).
  - (2′.1): every 𝓛-admissible subspace of dimension ≥ 2 is 𝓛₀-nondegenerate.
  - (2′.2): for every finitely generated subring R, F(x) ∈ R^× with l(x) ≠ 0 for all l ∈ 𝓛 has only finitely many pairwise non-proportional solutions x ∈ R^m.
  - Here X_o = 0, m = N − 1 ≥ 2, F = ∏_{pq∈E}(X_q − X_p), and 𝓛 = all X_q − X_p. For a simple graph the edge forms are pairwise independent, so 𝓛₀ consists of the edge forms.
    - For R = ℤ_S (the rationals whose denominators have no prime factor outside S), the solutions are the U_S-realizations with f(o) = 0. The values lie in R because they are sums of S-units along paths, and a product of elements of R that is a unit has unit factors. Proportional solutions differ by an S-unit, since a ratio of edge differences is an S-unit.
    - Finitely generated subrings of ℚ are exactly the rings ℤ[1/n], that is, the rings ℤ_S. The manuscript says so since the final revision, and it uses ℤ_S instead of ℤ[1/∏_{p∈S} p], where p also denoted vertices.
- *Condition (2′.1) ⇔ rook-rigidity.* Both directions were re-derived.
  - A non-collinear rook embedding, relabelled in ℚ with π(o) = (0, 0), spans a 2-dimensional admissible V on which every edge form is a multiple of s or of t. So no three edge forms are pairwise independent on V.
  - Conversely, if V violates the condition, the representatives λ_i of the proportionality classes of the restricted edge forms are linearly independent, and r ≥ 2 because they span V*. The coefficient map p ↦ (c_1(p), (c_2(p), …, c_r(p))) is injective, changes one coordinate along each edge, and has edges of both kinds.
- *GHT 2016, Thm 5.1.* Checked against the author's version.
  - Hypotheses: doubly connected (§4 there: at least one edge, connected after deleting any edge). Counting is up to S-equivalence εA + β, ε ∈ O_S^*, β ∈ O_S, which gives the same classes as x ↦ ux + a.
  - The proof (§10 there) attaches the cycle system (9) and relates its solutions to the arrow values of representations of graphs with the same vertices and edges and possibly further edges. Remark 7.5 needs only the inclusion: the edge differences of every realization solve (9).
    - It uses Theorem C (finitely many nondegenerate classes), which GHT derive in §9 from a 1988 Compositio paper of Evertse and Győry, not from the Acta Arithmetica paper cited as [15]. Until the third round the manuscript cited it as [GHT2016, Thm. C], which read as GHT's own result; it now says that they derive it from a theorem of Evertse and Győry [GHT2016, §9] (simulated referee A).
  - Inequivalent realizations give non-proportional solutions: if the edge differences of f′ are λ times those of f, then f′ − λf is constant, because G is connected, and λ ∈ U_S as a quotient of S-units.
  - The degenerate solution must be taken from one of the infinitely many realizations (all but finitely many are degenerate); then integrating gives an injective, non-collinear rook embedding. The manuscript states this since the second revision. The first revision said only "a degenerate solution", which leaves injectivity open. Since the final revision it also says why (g, f − g) is injective (f is) and not collinear (the set of edges is nonempty and proper). A solution of (9) need not integrate to an injective map: for C_4, the arrow values 1, 1, −1, −1 give the vertex values 0, 1, 2, 1.

**Remark 8.1.**
- Let s_m be the sum of the first m terms, ordered by exponent, and σ_m = Σ_{i≤m} 2^{e_i − e_1}.
- s_m ≠ 0 by nondegeneracy, and s_m is minus the sum of the remaining terms, which lie in 2^{e_{m+1}}ℤ.
- So 2^{e_{m+1}} ≤ |s_m| ≤ 2^{e_1} σ_m. Hence σ_{m+1} ≤ 2σ_m, σ_m ≤ 2^{m−1}, and 2^{e_n − e_1} ≤ σ_{n−1} ≤ 2^{n−2}.
- For n ≥ 3, (1, 1, 2, …, 2^{n−3}, −2^{n−2}) is a nondegenerate zero sum with ratio 2^{n−2}: a nonempty proper subset without the last term has positive sum, and one with the last term misses a positive term, so its sum is negative. The bound is sharp. (The first revision had (n−1)!.)
- So α = 2^{k−2}. The bound holds for every length up to k, and G_k is rook-rigid with cycles of length at most k, so Prop 7.4(a) with c = k gives (2^{k−2})^{M−1}; for k = 4 that is 4^5. Earlier versions used Remark 7.2 and gave the weaker (2^{k−1})^{M−1} (improved after simulated referee A, round 3). The list of all nondegenerate zero sums (±2^{f_i}) with |f_i| ≤ k − 2 contains a normalization of every nondegenerate zero sum of length k, as Corollary 1.4(b) requires.
- k = 4: Theorem 1.2(b) with α = 4 bounds every ratio by (4α)^M = 16^6 = 2^24, so after scaling all exponents lie in [0, 24]. `checks/k4_search.py` runs through all of them. There are 10 realizations with f(o) = 0 and smallest exponent 0, and the largest height of a ratio is 4, attained by 0, −3 at o, ℓ and −4, −2, −1. A brute force over integer values in [−70, 70] gave the same maximum.

## 8. Height bounds

- **Pairwise ratio bounds.** All bounds are bounds on pairwise ratios (projective heights), because zero sums and realizations are only defined up to scaling. After normalizing one entry to 1, every entry has height at most the pairwise bound. Individual heights are not meaningful without normalization.
- **Lean constants.**
  - Direction (a): (4^{j+1}β)^j for length j.
  - Direction (b): (4α)^M.

  The main theorem of the manuscript states exactly these.
- **Sharper constants.**
  - The hand proofs give (2^{j−1}β)^{j−1} and (2α)^{M−1}. The manuscript states these only in Remarks 6.2 and 7.2, marked as not formalized.
  - Within the method, the exponent j − 1 (respectively M − 1) is what the chain argument costs. No claim is made that it is optimal.
- **Size of M.** M grows like 2^{k/2} (M(20) = 2301). The manuscript says so in §1.2, and it says in §8 that the list procedures are not practical.

## 9. Counterexample search and independent checks

All runs below were repeated on 2026-12-12 with Python 3.15.2. The logs are `checks/run_k7.log` and `checks/run_arith.log`.

| Check | Command (from `paper/`) | Result |
|---|---|---|
| counts, SP, K_4-minor-free, 2-connected, triangle-free, route spans, rook-rigidity, matching cuts, longest cycles, Prop 4.7 | `python3 -I -B checks/graph_checks.py 7` | passed: counts k ≤ 24; G_k two-terminal SP (with negative controls), K_4-minor-free, 2-connected, route spans k ≤ 16; rook-rigid k ≤ 7; matching-cut-free k ≤ 6; longest cycle = k for k ≤ 9; φ ≤ −1 for proper subgraphs, k ≤ 7; 33.78 s |
| splitting, placement, both balancing recursions, potentials | `python3 -I -B checks/arith_checks.py 2026 300` | passed: 1191 placements, 269 balance-(a) cases (collision depth ≤ 2), 273 balance-(b) cases, 300 potentials, S = {2,3,5} |
| exhaustive balancing | `python3 -I -B checks/arith_checks.py 1 10 exhaustive 6` | passed: all 4868 zero-sum lists of ±2^s3^t (s ≤ 3, t ≤ 2) of length 2..6; all 248244 colourings with nonzero red sum; collision depth ≤ 3 |
| clean Lean rebuild | `sh verify_lean.sh` (in the checkpoint), Lean 4.24.0 | exit 0, warnings as errors, 21 modules |
| statement audit | `sh lean/verify_audit.sh` | exit 0; token scan, build, 68 axiom reports for 54 declarations with standard axioms only; about 10 s |
| edge list | `sh lean/verify_arcs.sh` | exit 0; `arcs k` equals Definitions 3.1/3.3, including order and orientation, and its edge set equals the closed form, for 3 ≤ k ≤ 10; about 10 s |
| k = 4, S = {2} | `python3 -I -B checks/k4_search.py` | largest height of a ratio of edge differences 4 (Remark 8.1); under 0.1 s |

**Specific counterexample attempts.**

- **(1, 1, 1, 1, −4), S = {2}.** See Example 6.3. Direct placement in G_5 fails, and one collision step handles it.
- **Cycles.**
  - For k ≥ 4, C_k has infinitely many inequivalent realizations, for example 0, 1, 1 + t, t for C_4 (Ruzsa's example, cited), and 0, 1, 1 + 2^m, 2^m, 2^{m−1}, … for longer cycles.
  - Their edge differences are degenerate zero sums.
  - Injectivity forbids only vanishing sums over cyclic intervals, while nondegeneracy forbids vanishing sums over arbitrary sets.
  - This is why a cycle cannot replace G_k (Proposition 9.2).
- **Degenerate route cycles of G_k.** The U_{2}-realization of G_4 with f(o) = 0, f(ℓ) = 3, f(r) = 2 and middle values 1 and 4 has the route-cycle tuples (1, 2, −1, −2), which is degenerate, and (4, −1, −1, −2), which is nondegenerate. Checked by hand.
- **Non-monochromatic closed colourings of route-cycle sums.** None was found; they are ruled out by Lemma 7.1, and the exhaustive check confirms this.
- **k = 4.** Every nondegenerate 4-term sum gives a K_{2,3} realization directly, and one of its 4-cycles carries the sum. Conversely, a K_{2,3} realization has a nondegenerate route cycle. Checked by hand and in `arith_checks.py`.

No counterexample to any claim of the manuscript was found.

## 10. Findings

1. **Superseded constants in the notes** (documentation). `009_bridge.md` argues with an older constant (3^{k−3}) and a different case split. The Lean proof and the manuscript use the argument of §5 above. The note is left unchanged as a historical record.
2. **Duplicate origin in `nodes k`** (harmless).
   - `nodes k (Decode)` lists the common origin of the two arms twice.
   - Only membership is used (`nodes_all` and the injectivity test in `graphTest`), so correctness is unaffected.
   - `vertexList (Audit)` is a duplicate-free list, with `vertexList_nodup`, `vertexList_all` and `vertex_count`.
3. **Generality of the formal theorem** (positive). The Lean transfer is proved for every `QUnits`, that is, for every U ⊆ ℚ^× with −U = U and 2U = U. The manuscript states the transfer at this generality and specializes it to S-units.
4. **Vacuity and finiteness** (scope).
   - The hypotheses of the list theorem (a complete list L of realizations or of solutions) can be met by finite lists because of the finiteness theorems of Evertse and of van der Poorten–Schlickewei. These theorems are not formalized and are not needed for the transfer itself.
   - The list theorem converts one complete list into the other. It does not produce either list, and the manuscript says so.
   - The empty list satisfies neither hypothesis for S = {2}, k = 3.
5. **Missing lemma supplied during the revision** (proof). Simulated referee A (minor point 19) argued from the fact that every cycle of G_k has at most k edges, and the new Proposition 7.4 needs this fact for G = G_k. The first draft neither stated nor proved it. Proposition 3.7(iv) now proves it.
6. **False general statement in the first draft** (proof, found by simulated referee B).
   - The first draft said in passing that rook-rigid graphs have no matching cut and that the matching-cut edge bound applies to them. Both fail for K_2.
   - Lemma 4.4 now requires at least three vertices, and Remark 4.6 restricts the statement about the bound accordingly.
   - Corollary 4.5, the statement about G_k, was correct throughout.
7. **Overstatement in the first draft** (framing, found by simulated referee A).
   - The phrase "for all lengths j ≤ k simultaneously" was presented as a property of G_k. Remark 5.3 shows that it follows from dyadic splitting alone.
   - The abstract and §1 now say that bounds and complete lists determine each other, and they attribute the shorter lengths to splitting.
8. **Misattributions in the first draft** (literature). See `novelty_assessment.md`:
   - the C_4 example and the parity argument for 2 ∉ S are Ruzsa's;
   - such graphs were introduced by Győry.
9. **Series-parallel structure** (not formalized). In the notes this is informal (`009_verified.md`, section "Prüfung und Grenzen"). The manuscript gives a proof and marks it as not machine-checked. The manuscript no longer uses it in the title or the abstract.

Found in the second round and handled in the second revision:

10. **Attribution of the matching-cut bound** (literature, simulated referee B). The bound ⌈3(n−1)/2⌉ is due to Farley and Proskurowski (1984). Bonsma, Farley and Proskurowski (2012) gave another proof and proved the conjectured characterization of the extremal graphs. The first revision credited the bound to the 2012 paper.
11. **Qualitative form of Proposition 7.4** (literature, simulated referee A). It follows from Evertse–Győry 1988, Thm 2′. The manuscript now proves that the condition there is equivalent to rook-rigidity, and it no longer calls the statement merely "essentially known".
12. **Imprecise paraphrase of the GHT argument** (found while checking the source). See Remark 7.5 above: the degenerate solution has to come from a realization.
13. **Scope of the series-parallel check** (scripts, simulated referee B). See §4.
14. **Constant in Remark 8.1** (simulated referee A). (n−1)! was replaced by the sharp 2^{n−2}.
15. **Proposition 7.4(b)** (simulated referee A). The rank compression was replaced by an injective relabelling, and the condition 2^m ≥ 2N by 2^m ≥ N.

Found in the third round (a focused check by simulated referee A against local copies of the sources) and handled in the final revision:

16. **Attribution of Theorem C of GHT** (literature). See Remark 7.5 above.
17. **Solutions versus realizations in the GHT paragraph** (wording). See Remark 7.5 above. The mathematics was unaffected.
18. **Sharper bound in Remark 8.1** (an improvement, not an error). See Remark 8.1 above.

The referee also checked the citation of Ruzsa's Thm 3.1 for the graph on ℚ, which they could not verify without the text. The local text of Ruzsa (2011), §3, states it for the graph on ℚ, so the citation stands.

Found after round 3:

19. **Brešar 2004** (literature; novelty risk 1 of `submission_assessment.md`). Read in full on 2026-12-12. Its results give Thm 4.2 (for k ≥ 4) and the basic S-primeness in Prop 4.7; see Remark 4.8 above. The manuscript now says so in §1.5, Remark 4.8 and §11.3.

## 11. Verdict

All mathematical claims that the manuscript states as theorems, propositions, lemmas or corollaries were re-derived independently. They are correct, with the constants stated.

The Lean development covers:
- Theorem 1.2 and Corollaries 1.3 (i)⇔(ii) and 1.4, in rational form;
- the graph counts and the rook-rigidity of G_k;
- the lemmas behind them, in integer form.

Not covered by Lean, with a hand proof or citation and, where applicable, a computer check:
- Proposition 3.7(ii)–(iv);
- Lemma 4.4, Corollary 4.5, Proposition 4.7, Remark 4.8 (a derivation from Brešar 2004);
- Remark 5.3, Proposition 7.4, Remark 7.5;
- the examples, including the k = 4 search of Remark 8.1 (a script, not a proof);
- the sharper constants;
- the effective cases;
- the discussion of prior work.
