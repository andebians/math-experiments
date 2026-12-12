# Simulated internal referee reports

**These are simulated internal referee reports, not external peer review.**

They were written on 12 December 2026 by three separate AI instances (Claude Opus 5.5 subagents in Claude Code). Each instance was briefed as a referee for one area and asked to look for errors rather than to confirm the paper. Each read a frozen copy of the manuscript and worked independently of the other two and of the author instance. No human expert has reviewed the manuscript.

| Referee | Area | Material in round 1 (section numbers of the round-1 version) |
|---|---|---|
| A | Diophantine equations, S-unit equations | Sections 1, 2, 5–8, 9.1, 9.3, 11.1, 11.2, 11.4, 12 |
| B | structural graph theory, S-prime graphs | Sections 3, 4, 9.2, 11.3, Theorem 1.1, figures |
| C | Lean 4 and formal verification | §1.4, Section 10, Appendix A, the Lean development and `lean/Audit.lean` |

**Process.**
1. **Round 1.** Each referee reviewed the first frozen copy (20 pages).
2. **Revision.** The manuscript and the companion documents were revised.
3. **Response.** The response to round 1 (below) went to all three referees, together with the revised manuscript and scripts.
4. **Round 2.** Each referee checked the responses to their own report and the corresponding changes, and reviewed the new material in their area.
5. **Second revision and response.** The manuscript was revised again; the response to round 2 is below.
6. **Round 3 (focused).** Referee A checked the rewritten Remark 7.5, Remark 8.1 and the attributions to Evertse–Győry and Győry–Hajdu–Tijdeman against local copies of the source texts, and the other changes made for their report. Referees B and C were not asked for a third round; the author instance checked the changes for their points (runs and negative tests, listed in the response to round 2).
7. **Final changes.** The changes made after round 3 are listed at the end. They include the comparison with Brešar (2004), which no simulated referee reviewed.

**Editing.** Local file paths in the reports were replaced by neutral descriptions. Otherwise the reports are reproduced as written. Section, theorem and page numbers inside each report refer to the version that referee read; the numbering changed between the rounds, for example Lemma 5.3 became Lemma 5.4. The notation also changed in the revisions:
- the half-cubes C_d became D_d;
- the bound B became β;
- "rigid" became "rook-rigid";
- the height parameter N of the palettes (Pal(N), N_j, N_G, and `QNear N` in Lean) became T, because N also denotes the number of vertices;
- the ring ℤ[1/∏_{p∈S} p] became ℤ_S.


## Round 1


### Referee report A

**Manuscript:** "Rational S-unit equations via realizations of a single series-parallel graph" (draft of 12 December 2026, review copy `review_r1`, 20 pages).

**Scope of this report:** Section 1 (claims and introduction), Section 2, Sections 5–8, §9.1 (with Propositions 9.1 and 9.2), §9.3, §11.1, §11.2, §11.4 and Section 12. I read the whole paper once. Page numbers refer to the compiled review PDF.

#### 1. Summary

For k ≥ 3 the paper builds a graph G_k from two "half-cubes" C_a and C_b, where a = ⌊k/2⌋ and b = ⌊(k−1)/2⌋. Here C_d is the spanning subgraph of the d-cube made of two copies of C_{d−1} joined by two switch edges. The two half-cubes are glued at their bottom vertices o, and an extra closing edge joins their tops ℓ and r. Then G_k has N = 2^a + 2^b − 1 vertices and 3(N−1)/2 edges. Every monotone bottom-to-top path ("route") in C_d has d edges, so every "route cycle" has exactly k edges.

Theorem 1.2 deals with an arbitrary U ⊆ Q^× with −U = U and 2U = U, and has two parts:
- **(a)** A uniform bound B on the heights of ratios of edge differences of injective U-realizations of G_k gives the bound (4^{j+1}B)^j for nondegenerate zero sums of every length j ≤ k.
- **(b)** A bound α for nondegenerate zero sums of length exactly k gives (4α)^M for all realizations.

The proof of (a):
1. Split dyadically a term of minimal 2-adic valuation. This preserves nondegeneracy and distinct subset sums.
2. Place the partial sums on the two arms.
3. Handle subset-sum collisions by an induction over two-coloured, possibly degenerate, zero sums.

The proof of (b):
1. Apply a balancing lemma to route cycles.
2. Integrate the two colour classes to potentials.
3. Use that G_k is rigid (S-prime): every injective "rook" drawing of G_k is collinear.

Corollaries 1.3 and 1.4 give the qualitative equivalence and a conversion of complete finite lists. The transfer, the rigidity and the list conversion are reported to be formalized in Lean 4.

#### 2. Overall assessment and recommendation

**Correctness.** In the sections assigned to me I found no mathematical error. Each proof I was asked to check is correct as written, apart from the small imprecisions listed below. The constants claimed are what the arguments give, including the sharper ones in Remarks 6.2 and 7.2. Two ideas are neat: the 2-adic splitting, which controls nondegeneracy and subset sums at the same time (Lemma 5.2), and the coloured induction of Lemma 6.1, which works around subset-sum collisions.

**Problems.**
1. The abstract and introduction claim more than is proved: "are equivalent", "simultaneously for all lengths", "a slightly larger graph" (M1).
2. The literature positioning misses the most relevant precursor. Győry's arithmetic graphs and the △-connectivity finiteness theorems of Győry–Hajdu–Tijdeman Part I are the k = 3 prototype of Theorem 1.2(b). The paper also credits Ruzsa with introducing difference graphs of units; the papers it cites credit Győry (M2).
3. The rigidity half holds for every rigid graph, by an easy argument, and has a converse. Qualitatively, it is very probably contained in the Evertse–Győry finiteness criterion [15] applied to graph forms. The paper states none of this, so §1.5 "What is new" is not yet accurate (M3).
4. The paper gives no application. The one it sketches (Remark 8.1) overlooks that S = {2} is elementary for every k, and several effectivity statements need correction (M4).
5. Several symbols are overloaded, which makes Sections 1 and 5–8 hard to read (M5).

**Significance.** The main theorem is a clean, correct and elementary reformulation. I see the following as genuinely new:
- direction (a): the placement lemma and the collision induction;
- the construction of a triangle-free rigid graph whose cycles all have length ≤ k and whose route cycles have length exactly k;
- the explicit constants.

Corollary 1.4 follows routinely from Theorem 1.2 plus enumeration. For a good specialist journal, the paper's interest depends on correct positioning and on at least one concrete consequence. In its present form I find it borderline.

**Recommendation: major revision.**

#### 3. Major issues

##### M1. The main result is overstated

**Location:** abstract (p.1); last paragraph before §1.1 (p.2); §1.5(1) (p.4); §11.2 (p.18).

**What is wrong.**
1. Theorem 1.2 and Corollaries 1.3–1.4 transfer bounds, and complete lists obtained from bounds. Nothing in the paper relates an individual realization to an individual zero sum. "Are equivalent … to the nondegenerate solutions" (abstract) and "are equivalent to the nondegenerate zero sums" (§1.5) read as a correspondence between solution sets.
2. "For all lengths 2 ≤ j ≤ k simultaneously" is not a property of G_k. Lemma 5.2(a) alone gives the following:

   > If all nondegenerate zero sums of length k in an admissible U have ratios of height ≤ α, then those of every length 2 ≤ j ≤ k have ratios of height ≤ 2α.

   Proof: split a term x_{i₀} of minimal 2-adic valuation up to length k. The result is nondegenerate, and its terms include every x_i (i ≠ i₀) and x_{i₀}/2. This is exactly the second bullet of the proof of Lemma 7.1.

   So (ii)⇔(iii) in Corollary 1.3, and "all lengths" in Corollary 1.4(a), need no graph. What G_k contributes is the equivalence with length exactly k.
3. "Slightly larger": N(k) grows like 2^{k/2}. For k = 20, N = 1535 and M = 2301, against 20 vertices for the cycle C_20. The bound in (b) is then (4α)^{2301}.

**Fix.**
- Rephrase the abstract and §1.5(1), for example: "explicit bounds (and complete lists) for nondegenerate zero sums of length k and for realizations of G_k determine each other; by Lemma 5.2(a) the former also control all shorter lengths."
- State (ii)⇔(iii) of Corollary 1.3, with constant 2α, as a separate remark.
- Delete "slightly".
- In §11.2, add "as far as bounds are concerned".

##### M2. Missing precursor and misattribution: Győry's arithmetic graphs; the △-connectivity theorems of [17]

**Location:** §1 (p.1, "Difference graphs of S-units were introduced by Ruzsa [26]"); §1.5 (p.4); §11.1 (p.17).

**What is wrong.**

*Attribution.* Both follow-up papers cited in the manuscript credit Győry, not Ruzsa, with introducing these graphs:
- the introduction of [17] in its arXiv version (1408.5873, the number the manuscript gives for [17]) cites Győry's papers of 1972, 1980 and 1982;
- the introduction of [8] (arXiv 1409.2218) also credits Győry.

Relevant items, whose existence and data I checked in zbMATH but which I have not read:
- K. Győry, *On certain graphs composed of algebraic integers of a number field and their applications. I*, Publ. Math. Debrecen 27 (1980), 229–242 (Zbl 0466.05047);
- K. Győry, *On certain graphs associated with an integral domain and their applications to Diophantine problems*, Publ. Math. Debrecen 29 (1982), 79–94 (Zbl 0522.10013);
- K. Győry, *On arithmetic graphs associated with integral domains*, in: A Tribute to Paul Erdős, CUP 1990, 207–222 (Zbl 0727.11039); Part II in Colloq. Math. Soc. János Bolyai 60 (1992), 365–374 (Zbl 0798.11042);
- K. Győry, *On certain arithmetic graphs and their applications to diophantine problems*, Funct. Approx. Comment. Math. 39 (2008), 289–314 (Zbl 1226.11046).

Part II [18] lists the 1980 and 2008 papers among its references (Crossref record).

*Substance.* In the arXiv version of [17], the section on △-connectedness (Section 5, proofs in Section 10) contains finiteness theorems for representations of a graph G:
- Thm 5.1: G and its triangle graph G^△ are connected. The vertices of G^△ are the edges of G, adjacent when they lie in a common triangle.
- Thm 5.2: G and an auxiliary graph ℋ(G) are connected. The vertices of ℋ(G) are the △-components, adjacent when they share at least two vertices.
- Thms 5.3, 5.4: explicit bounds for the number of exceptional classes.
- A remark that an earlier, less precise but effective, version of the result these theorems rely on (their Theorem D, from Győry's 2008 paper) is in Győry (1980).

These are the k = 3 analogue of Theorem 1.2(b): a triangle carries a 3-term zero sum, and △-connectivity forces all edges into one ratio class. They are also rigidity statements in disguise:
- in a rook embedding every triangle is collinear;
- triangles sharing an edge lie on the same line;
- collinear △-components sharing two vertices lie on the same line.

So connectivity of G and ℋ(G) implies rigidity. §1.5(2) must be compared with this.

All theorem numbers above are those of the arXiv version, which I read in the ar5iv HTML rendering; the published version may differ. The manuscript attributes "effective finiteness results under connectivity conditions on auxiliary graphs" to [18] and calls "[18, Thm. 5.1]" the closest earlier statement. I could not access [18], so I could not verify either claim. Please check which paper and theorem is meant.

*In the paper's favour.* For k ≥ 4, G_k is triangle-free (Proposition 3.7(ii)), so the triangle criteria say nothing about G_k. This should be said explicitly.

**Fix.**
- Credit Győry for introducing these graphs.
- Add a comparison with Győry's results and with §5 of [17] to §1.5 and §11.1.
- Correct the [17]/[18] attributions.
- The arXiv version of [17] contains a remark (Remark 2, Section 10) that the nondegeneracy notion for cycles does not carry over to abstract graphs. The paper can be read as a partial answer to that remark, for questions about bounds; saying so would help the motivation.

##### M3. The rigidity half holds for every rigid graph, has a converse, and is probably contained qualitatively in [15]

**Location:** §1.5(2) (p.4); §7 (pp.12–13); Proposition 9.2 (p.14); §11.2 (pp.17–18); Q12.1 (p.18).

**(A) General statement.** Let G be connected and rigid with circumference c, and let U = −U. Suppose α bounds the ratios in all nondegenerate zero sums in U of length ≤ c. Then the edge differences of every U-realization of G are pairwise ≍_{α^{M−1}}-related.

Proof:
- Let R be a union of components of the graph on E(G) that joins e and e′ when δ_e ≍_α δ_{e′}.
- The signed differences around any cycle form a zero sum of length ≤ c.
- Every zero sum is a disjoint union of nondegenerate zero sums: remove a minimal vanishing subset and repeat. Each piece is monochromatic.
- So δf·1_R sums to 0 around every cycle, hence equals δg for some g.
- (g, f − g) is a rook embedding, and rigidity gives R = ∅ or R = E(G).

This needs neither route cycles nor Lemma 3.6, nor the induction of Lemma 7.1.

For G_k one has c = k:
- every cycle through the closing edge is a route cycle, because o is a cut vertex of G_k − ℓr and every bottom-to-top path in the series-parallel graph C_d has exactly d edges;
- every other cycle lies in one arm and has length ≤ 2a ≤ k.

I confirmed by brute force for k ≤ 8 that the circumference is exactly k. If 2U = U, Lemma 5.2(a) reduces lengths ≤ k to length k with constant 2α. This recovers Theorem 1.2(b) with the constant (2α)^{M−1} of Remark 7.2.

**(B) Converse, stronger than Proposition 9.2.** Let G be connected and not rigid, with n ≥ 3 vertices, and let S contain all primes < n. Then G has U_S-realizations with unbounded edge ratios.

Construction:
- take a non-collinear rook embedding (π₁, π₂) with integer coordinates in {0, …, n−1};
- put f_T = π₁ + T·π₂ with T ∈ U_S and |T| ≥ n;
- horizontal edges have differences that are nonzero integers of absolute value < n, hence S-units; vertical edges have T times such integers;
- f_T is injective, and both kinds of edge occur because G is connected.

Consequences:
- A connected graph has, for every finite S, finitely many U_S-realizations up to affine maps if and only if it is rigid. The "if" part uses the finiteness theorem. This is the precise content of §1.5(2), which the paper supports only with cycles.
- Any graph that answers Question 12.1 "for all admissible U" must be rigid.

**(C) Probable overlap with [15].** The zbMATH review of [15] (Zbl 0595.10013) describes the Evertse–Győry criterion as follows:
- F(x) = b has finitely many solutions for every finitely generated ring R and every b
- if and only if every L-admissible subspace of dimension ≥ 2 is L₀-nondegenerate, meaning that it carries restricted factors that are linearly dependent but pairwise linearly independent.

Apply this to the graph form ∏(X_q − X_p), with X_o = 0:
- Let V be a degenerate admissible subspace. Write u ↦ X_u|_V in a basis of representatives of the proportionality classes of the restricted edge forms. This gives an injective map V(G) → K^r with r ≥ 2 in which every edge changes exactly one coordinate, hence a non-collinear rook embedding.
- Conversely, a non-collinear rook embedding spans a degenerate admissible subspace of dimension 2.

If this reading is right, the criterion of [15] for graph forms is exactly rigidity, and the qualitative half of the rigidity story is classical. I could not read [15].

**Fix.**
- State (A) and (B) as a proposition.
- Present Theorem 1.2(b) as the quantitative case of (A) for G_k.
- Check [15], or the 2015 book of Evertse and Győry, and discuss it in §11.2.
- Rewrite §1.5 to name the new parts precisely.

##### M4. No application; S = {2} is elementary; effectivity statements

**Location:** §1 (p.1); p.3 "nobody knows how to compute them"; Remark 8.1 (p.14); §11.4 (p.18).

1. **S = {2} is elementary for every length.** Let x_i = ±2^{e_i} form a nondegenerate zero sum with e_1 ≤ … ≤ e_n. For m < n:
   - the partial sum x_1 + … + x_m is nonzero, by nondegeneracy;
   - it is divisible by 2^{e_{m+1}};
   - its absolute value is at most m·2^{e_m}.

   Hence 2^{e_{m+1} − e_m} ≤ m, and all ratios have height ≤ (n−1)!. The same works when S consists of one prime. Exhaustive search gives the exact maximum 2^{n−2} for n ≤ 7.

   So Theorem 1.2(b) and Corollary 1.4(b) give explicit bounds, for example (4·(k−1)!)^M, and explicit lists of the U_{2}-realizations of G_k for every k. Remark 8.1 instead presents S = {2} as covered by Bajpai–Bennett for k = 4, 5 only.
2. **Bajpai–Bennett.** Their published abstract (Acta Arith. landing page, arXiv 2308.05162) speaks of a set of primes S with at most three elements. The zbMATH review (Zbl 1552.11032) says that S is a set of places containing the infinite ones, with |S| ≤ 3. The manuscript follows the second reading.
   - Please quote the theorem: its number, whether the equation is homogeneous, and whether ∞ is counted.
   - If ∞ is not counted, Remark 8.1 also covers S = {2, p, q}.
3. **Vojta.** Vojta's thesis is cited ("for four terms they refer to Vojta's thesis") but is missing from the bibliography. Add it with the precise statement used.
4. **§11.4, announcements.** "Announcements of such a result have appeared recently; … not aware of a publicly available proof." Give a reference or delete the sentence.
5. **§11.4, "would require".** "In general they would require an effective version of the subspace theorem" is too strong; write "seem to require".
6. **No consequence.** The paper gives no consequence of the reformulation. A worked example would show that the machinery can be used, for instance all U_{2}-realizations of G_5 or G_6 with the bounds of Theorem 1.2. Better still would be a statement about difference graphs that follows from it.

##### M5. Overloaded symbols

**Location:** throughout; worst in §1.1–1.2 (p.2), §3 (p.6), §§5–8 (pp.10–14).

- **C** has four meanings: C_d is the half-cube; C_k is the cycle; C_n = 4^{n+1}B is the constant in Lemma 6.1; a generic C appears in "C-closed". The half-cube C_2 and the cycle C_4 are the same graph.
- **B** is both arm B (Definition 3.3, Lemma 5.3, §7) and the bound B (Theorem 1.2(a), §6).
- **N** is N(k) and also the parameter in ≍_N, Pal(N), N_j and N_G.
- **M** = M(k), but the number of edges is m in §2.3.
- **L** is the list in §8 and also the layers L_0, L_1.
- **R** is a closed set, and R(L) is the list of quotients.
- **v** is the valuation and also a vertex.
- **a, b** are the arm sizes and also the exponents in Appendix A.
- **l and ℓ** appear side by side.
- **≍** usually means "of the same order of magnitude".

**Fix:** rename, for example H_d for half-cubes, Z_k for cycles, κ_n for the constants, and 𝒜/ℬ or left/right for the arms.

#### 4. Minor issues

1. **Abstract, "neither used nor formalized".** Proposition 9.2's "in particular" uses the finiteness theorem, and Corollary 1.4's hypotheses can be satisfied only because of it. Write "not used in the proofs of Theorem 1.2 and Corollary 1.4".
2. **Abstract, cycles.** "For cycles … fails" should read "for cycles of length ≥ 4"; C_3 = G_3.
3. **p.2, C_4.** The claim holds for every nonempty S: take 0, u, u + t, t with u, t ∈ U_S and t ≠ ±u.
4. **pp.2, 5, admissible sets.** Admissible means exactly a union of cosets of ⟨−1, 2⟩. State this as a characterization; the extra generality beyond groups is formal.
5. **p.2, "defined only up to scaling".** True only when U is a group, or for scaling by its stabilizer.
6. **Theorem 1.2, B and α.** Say whether they are integers; ≍_N is defined for integers and the Lean statement uses natural numbers.
7. **Theorem 1.2(b), exponent.** The proof gives (4α)^{M−1}. The weaker statement is harmless but could be mentioned next to "the constants are the ones in the formal proof".
8. **§2.3, normalizations.** "Same normalizations iff they differ by an affine map" needs G connected.
9. **Definition 5.1.** The display is confusing for d = 1, 2. Write the head u/2^d, then (u/2^i) for 1 ≤ i ≤ d, then x_2, …, x_n.
10. **Lemma 6.1, Case 2.** The negation of distinct subset sums gives P and Q not both empty; add "after exchanging P and Q". Example: x = (1, 1, −1, −1) with i₀ = 1 may give P = {2, 3}, Q = ∅.
11. **Lemma 6.1, Case 1.** Case 1 forces x to be nondegenerate; one sentence would clarify the induction.
12. **Example 6.3.** Name the positions of P and Q.
13. **§8.** Clarity points only; Φ_j and Ψ are correct.
    - Use max H(q) instead of the sum λ(L).
    - Define the edge order in the paper.
    - Fix the reconstruction paths in Ψ, since the arms contain cycles; for example, initial segments of routes (Lemma 3.5(iii)).
    - Note that soundness holds for every L; only completeness needs the hypothesis.
    - Define "palette".
    - Replace "subtuple" by "set of positions in {2, …, j}".
14. **Remark 8.1.** "The infinite places" should be "the infinite place".
15. **§9.1, G_3.** "Exactly the zero sums" should be "correspond bijectively, via the route-cycle tuple, to the zero sums".
16. **§9.1, Proposition 9.1(i).** It should state that all four terms occur, up to sign, as edge differences.
17. **§9.3, parity.** The parity fact holds for every S with 2 ∉ S. So G_k has no U_S-realizations for odd k, and Γ_{U_S} is bipartite. Cite [8, Thm. 1.2] for the single-prime case. Q12.2 only makes sense for even k.
18. **Q12.3, number fields.** The proofs of §§5–7 use only a valuation v with v(2) > 0 and a height with H(rs) ≤ H(r)H(s), H(−r) = H(1/r) = H(r) and H(2) = 2. They seem to go through verbatim for v_𝔭 with 𝔭 | 2 and the absolute height. Include this, or explain what fails.
19. **§11.2, "m+1 terms vs N(k)".** Misleading: all cycles of G_k have length ≤ k, so the minimal relations among the edge forms involve at most k forms. Rigidity handles degenerate relations; it does not reduce the number of terms.
20. **§1, subspace theorem.** Cite Schlickewei's p-adic subspace theorem (Arch. Math. 29 (1977), 267–270; Zbl 0365.10026) and Yu's p-adic linear forms.
21. **§1, [28].** According to its zbMATH review, [28] is the final version of the 1982 Macquarie report, and Evertse obtained the result independently.
22. **Title.** "Series-parallel" plays no role in the proofs; "rigid" or "S-prime" is more apt. MSC 05C83 is peripheral.
23. **Exponent M.** M is exponential in k (M = 2301 for k = 20); comment in §1.2.

#### 5. Typos and wording

- **Abstract.** "j ≤ k" should read "2 ≤ j ≤ k".
- **p.2, §1.2.** "Fix an orientation": refer to Definition 3.3.
- **p.6.** "realise" should be "realize".
- **p.13.** "Any fixed order would do": define the order.
- **p.14.** "infinite places".
- **p.18.** "Announcements …" is vague.

#### 6. What I checked in detail

**Arithmetic proofs, line by line.**
- **Lemma 2.1** and its consequences.
- **§2.2:** the nondegeneracy criterion and the equivalence of the two forms of distinct subset sums.
- **Lemma 5.2(a):** the cases c = 0, 0 < c < 1, c = 1; v(m/2^d) ≤ −1; the case d = 0.
- **Lemma 5.2(b):** the oddness argument and the valuation comparison.
- **Lemma 5.3:** closing edge, injectivity, occurrence of every term.
- **Lemma 6.1:**
  - Case 1: d ≥ 0, and the relation 2B (or B when d = 0).
  - Case 2: the zero sums y and z, membership in U, lengths ≤ n − 1, inheritance of closedness via ε ∈ {1, −1, 2} and 2C_{n′} ≤ C_n, the final subtraction.
  - The induction stays within lengths ≤ k.
- **Theorem 1.2(a):** C^{j−1} ≤ (4^{j+1}B)^j.
- **Remark 6.2:** C_n = 2^{n−1}B works.
- **Example 6.3.**
- **Lemma 7.1 and Remark 7.2.**
- **Theorem 1.2(b):** route-cycle zero sum of length a + 1 + b = k; closedness of the colouring; Lemmas 3.5(i) and 3.6 (re-derived); injectivity of (g, h); the rigidity cases; the exponent M − 1.
- **Corollary 1.3.**
- **Corollary 1.4 and §8:** B = α = λ(L) satisfy the hypotheses; Pal(N) = {q : H(q) ≤ N}; completeness and soundness; edge cases. The lists are exactly the normalizations, as sets.
- **Propositions 9.1, 9.2 and §9.3.**

**Hypotheses.**
- Only −U = U and 2U = U are used in Theorem 1.2. Corollary 1.4 also uses the group structure and the finiteness of S, as it should.
- The hypotheses are never vacuous for nonempty admissible U: splitting (u, −u) gives nondegenerate sums of every length, and splitting then placing (u, u, −2u) gives realizations of every G_k.

**Formal statement.** The constants match `Audit.main_transfer` in `lean/Audit.lean`.

**Numerical checks** (scripts `gk.py`, `arith.py` in `(private scratch directory of referee A, not published)`):
- **Lemma 5.2, exhaustive:** 10,800 cases, {2,3}-units with exponents in [−1, 1], length ≤ 4, d ≤ 3.
- **Lemma 5.3:** random data for k = 5 and 6.
- **Proposition 9.1, exhaustive:** 14,222 cases for (i) and 31,300 for (ii), exponents in [−2, 2].
- **Proposition 9.2:** k ≤ 9, m ≤ 12.
- **G_k for k ≤ 8:** counts agree with the formulas; circumference = k; maximum degree = k − 1.
- **S = {2}:** the maximal ratio for n ≤ 7 is 2^{n−2}.

**Literature consulted.** Abstract and landing pages, zbMATH, Crossref, and the ar5iv HTML of [17] and [8]; no PDFs:
- [2]: arXiv abstract, publisher landing page, zbMATH review;
- [17]: arXiv abstract and HTML;
- [18]: Crossref record, zbMATH entry (no review);
- [8]: arXiv abstract and HTML;
- [26], [15], [28], [5], [23], Győry's papers and Schlickewei: zbMATH.

Verified as stated in the manuscript:
- [8, Thm 1.8], in the arXiv numbering;
- the "cubical" theorem of [17] (Thm 6.1 in the arXiv version);
- the definition of a nondegenerate cycle in [17], §3;
- the bound of [5].

#### 7. What I did not check

- **Sections outside my part.** Sections 3–4 (except Lemmas 3.5(i) and 3.6), Section 10, Appendix A, the figures, §11.3.
- **The Lean development.** Only `Audit.lean` is in the review copy, so I could not see the definitions of `FixedBound`, `QEqBound` and `QUnits`.
- **Claims I could not verify:** [18, Thm 5.1] and "additional edges"; [15, §4] and [15, Lemma 2]; [26, p. 679]; the statement attributed to Vojta's thesis; the exact theorem of Bajpai–Bennett; [23, Thm 6] and [23, Cor. 2]; the definition of L₀-nondegeneracy in [15], which I know only from the zbMATH review.
- **Literature search.** I did not search systematically for earlier qualitative "rigid if and only if finitely realizable" statements in the decomposable-form literature.


### Referee report B (simulated internal review): graph theory

**Manuscript:** "Rational S-unit equations via realizations of a single series-parallel graph". Frozen review copy review_r1: main.tex (1469 lines), main.pdf (20 pages), draft of 12 December 2026.

**Remit:**
- Sections 3 and 4;
- §9.2;
- the graph-theoretic statements in Section 1 (Theorem 1.1 and the sparsity claims);
- §11.3;
- Figures 2, 3 and 4.

Page numbers refer to main.pdf.

#### 1. Summary of the paper

The paper links realizations of a finite graph by S-units to nondegenerate zero sums of S-units. A realization is an injective map f: V → Q whose differences along edges are S-units.

**The graph.** For k ≥ 3, the graph G_k is built from two recursively defined spanning subgraphs C_a and C_b of the cubes Q_a and Q_b, where a = ⌊k/2⌋ and b = ⌊(k−1)/2⌋. The two are glued at their bottom vertex o, and their tops ℓ and r are joined by a "closing edge". Every bottom-to-top route of C_d has exactly d edges, so every "route cycle" of G_k has exactly k edges.

**Sections 3–4 (graph-theoretic core):**
- Counts: N = 2^a + 2^b − 1 vertices and M = 3(N−1)/2 edges.
- G_k is 2-connected and two-terminal series-parallel, and triangle-free for k ≥ 4.
- Potential lemma: edge functions that vanish on all route cycles are coboundaries.
- Main point: G_k is "rigid". Every injective map V(G_k) → X × Y under which adjacent vertices share a coordinate is collinear; equivalently, G_k is S-prime in the sense of Klavžar–Lipovec–Petkovšek (KLP). The proof goes through a "corner lemma" for C_d.
- Consequences: G_k has no matching cut, and by the Bonsma–Farley–Proskurowski (BFP) bound it has the fewest edges possible for an S-prime graph on N vertices.

**§9.2.** Cycles fail: they have S-unit realizations whose ratios have unbounded height, and they have non-collinear rook embeddings.

Rigidity is the input for direction (b) of the transfer theorem, which is outside my remit.

#### 2. Overall assessment and recommendation

**The mathematics in my part is correct.**
- I checked every proof in Sections 3–4 and Proposition 9.2 line by line and found no mathematical error.
- Extensive computer checks agree with every claim (Section 6). They include exhaustive rigidity checks for k ≤ 9 (the paper checks k ≤ 7) and an exhaustive check of Lemma 4.1(a) and (b) for d ≤ 5.
- The corner lemma is a neat short induction, and the rigidity proof built on it is clean and short.

**What is not in order is how the graph-theoretic contribution is positioned, and several statements around it:**
1. The claim "every G_k is S-prime" was never checked against the literature on S-prime graphs of connectivity 2; the manuscript says so itself. G_k is a *basic* S-prime graph of connectivity 2, precisely the class Brešar (2004) characterized and for which he gave infinite families. The answer could change claim (2) of "What is new".
2. Two general statements about matching cuts are false as written (counterexample K_2).
3. C_k (the cycle) and C_d (Definition 3.1) collide exactly where cycles are contrasted with G_k.
4. "Rigid" is a poor name for S-prime in a graph-theory venue.
5. The title and abstract stress series-parallelness, which no proof uses.

**Recommendation: major revision.** The required changes concern literature, accuracy and presentation, not the proofs.

As a stand-alone graph-theory result, my part would be slight: a short S-primeness proof for one family. Its value lies in its use for the transfer theorem, and it is adequate for that once the points below are fixed. Adding the basic-S-primeness statement sketched under M1 would make it a more substantial graph-theoretic contribution, unless it is already in Brešar 2004.

#### 3. Major issues

##### M1. The novelty of "G_k is S-prime" is unchecked, and G_k is in fact a basic S-prime graph of connectivity 2

**Location:** §1.5 "What is new", item (2) and the paragraph after it (p. 4); Remark 4.5 (p. 10); §11.3 (p. 18).

**What the paper says.** Item (2) claims "the observation that the property of the graph behind this is rigidity, also called S-primeness, with a short proof that every G_k is rigid". §11.3 ends: "We have not checked whether Theorem 4.2 can be derived from the characterizations in [Bresar2004, KLP2002, KlavzarPeterin2005]; our proof is direct and formalized."

**What is wrong.**

1. **The check is left open.** A submitted paper cannot leave this question open. A graph-theory referee will read the sentence as an admission that nobody knows whether the graph-theoretic claim is new.

2. **The paper never mentions basic S-prime graphs.** The word "basic" does not occur, although this is the central notion of the literature the paper cites.
   - Following Lamprey and Barnes, KLP 2002 define basic S-prime graphs recursively: S-prime graphs on at least three vertices with no proper basic S-prime subgraph. They also simplify this definition.
   - Their Theorem 6 is the result Remark 4.5 cites for A_n. It states that A_n is *basic* S-prime for every n ≥ 3.
   - Source: the zbMATH review of KLP 2002, Zbl 0997.05085, which I read. It also confirms A_3 = K_{2,3} and remarks that few basic S-prime graphs are known.

3. **G_k is itself basic S-prime: no proper subgraph of G_k on at least three vertices is S-prime.**
   - I checked this by computer for 3 ≤ k ≤ 8 (Section 6) and give a short general proof sketch below.
   - G_k has connectivity exactly 2 for k ≥ 4: it is 2-connected, and {o, ℓ} separates the interior of arm A from r.

4. **Brešar addresses exactly this class.**
   - Brešar's ENDM extended abstract (2000): I read the zbMATH summary via the zbMATH API (document id 6600251). It says the paper characterizes S-prime graphs of connectivity 2, which yields a considerably larger class of examples, and introduces "simple" S-prime graphs and a graph "extension" concept.
   - The journal version (Discrete Math. 282 (2004) 43–52): a web search returned a library-catalogue record. Its abstract, as the search tool rendered it, describes a structural characterization of *basic* S-prime graphs of connectivity 2, used to present several infinite families of basic S-prime graphs. I could not open that record, the publisher's page or the full text, so I cannot tell whether G_k is covered.
   - Either way, G_k lies squarely within the scope of that theorem. It is possible that the S-primeness of G_k, or the whole family, follows from Brešar 2004 or appears in it.

5. **A reference is missing.** Lamprey and Barnes, "A characterization of cartesian-quasiprime graphs", Congr. Numer. 109 (1995) 117–121 (Zbl 0904.05075), introduces "basic quasiprimes" and rules that generate all other quasiprime graphs from them. Brešar 2004 cites it; the paper does not.

**Answer to the question in the brief** (is the rigidity of G_k obviously contained in a known characterization?):
- **Not obviously.** The general characterizations the paper cites reformulate S-primeness but do not decide it for G_k:
  - KLP 2002, Theorem 1: a connected graph on at least three vertices is S-composite iff it has a nontrivial path k-colouring.
  - Klavžar–Peterin 2005: labellings via quotient graphs.
  - Applying either to G_k needs an argument like Lemma 4.1. Recognizing S-prime graphs is coNP-complete in general (Hellmuth 2013, arXiv:1205.0991; I read the abstract), so there is no general shortcut.
- HOS 2012 concerns diagonalized Cartesian products. These contain a nontrivial Cartesian product as a spanning subgraph, and G_k is too sparse to contain one. For every k, a spanning product of two connected nontrivial factors on N(k) vertices would have more than M(k) edges, and N(k) is odd. So HOS 2012 does not apply directly.
- **The open point is Brešar 2004, and it must be settled before submission.**

**Suggested fix.**
1. Read Brešar 2004 and Lamprey–Barnes 1995. State whether (i) G_k belongs to one of Brešar's families and (ii) the S-primeness of G_k follows from his connectivity-2 characterization.
2. If either holds, reduce item (2) of "What is new" to "a short, self-contained, formalized proof", with attribution.
3. Unless it is in Brešar 2004, add "G_k is basic S-prime" as a proposition (proof sketch below). It sharpens Remark 4.5, and it is the one place where the series-parallel structure would actually be used (see M5).
4. Delete "We have not checked …".
5. In Remark 4.5, say "basic S-prime" for A_n.

**Proof sketch that G_k is basic S-prime** (mine; checked by computer, see Section 6).

*Setup.* Put φ(H) = 2e(H) − 3v(H) + 3.
- φ(K_2) = −1, and φ(G_k) = 0.
- φ is additive when two graphs are glued at one vertex (series composition, or blocks at a cut vertex).
- φ(X ∥ Y) = φ(X) + φ(Y) + 3 when two graphs are glued at two vertices.
- Call a subgraph of a two-terminal graph *terminal-spanning* if it is a nonempty union of paths between the terminals.

*Steps.*
1. **Terminal-spanning subgraphs of C_d.** Every terminal-spanning subgraph P of C_d (terminals 0^d and 1^d) has φ(P) ≤ −1, with equality only for P = C_d.
   - Induction on d. A terminal path of C_d uses exactly one switch edge, so it is either (path in L_0 from s to t′) followed by t′t, or ss′ followed by (path in L_1 from s′ to t).
   - Hence P = (Q_0 · t′t) ∥ (ss′ · Q_1), or only one of the two parts, with Q_i terminal-spanning in L_i.
   - So φ(P) = φ(Q_0) + φ(Q_1) + 1, or φ(P) = φ(Q_i) − 1.
2. **2-connected subgraphs of C_d.** Every 2-connected subgraph B of C_d has φ(B) ≤ −1.
   - Either B lies in one layer (induction), or B meets both layers.
   - In the second case B uses both switch edges, since these form the edge cut between the layers.
   - Every edge of B lies on a cycle through ss′, and such a cycle uses both switch edges. So B is terminal-spanning, and step 1 applies.
3. **2-connected subgraphs of G_k.** Write G_k = C_a ∥ (C_b · rℓ) with terminals o and ℓ. A 2-connected subgraph B of G_k either lies in one arm (ℓ has degree 1 in C_b · rℓ), and step 2 applies; or, by the same cycle argument, B = P_A ∥ (Q_B · rℓ) with P_A and Q_B terminal-spanning in the arms. Then φ(B) = φ(P_A) + φ(Q_B) + 2 ≤ 0, with equality only for B = G_k.
4. **Conclusion.** Summing over components and blocks, every proper subgraph H of G_k with at least one edge has φ(H) ≤ −1, that is, e(H) < 3(v(H) − 1)/2.
   - By BFP, H has a matching cut.
   - If v(H) ≥ 3, H is therefore not S-prime (by the lemma in M2).
   - Hence G_k is basic S-prime for every k ≥ 3.

##### M2. Two general statements about matching cuts are false for graphs on two vertices; Corollary 4.4 is stated for G_k but used in general

**Location:** Remark 4.5 (p. 10); the sentence after Corollary 4.4 (p. 10).

**(a) The BFP bound does not apply to all rigid graphs.** Remark 4.5 says: "Every graph on n ≥ 2 vertices without a matching cut has at least ⌈3(n−1)/2⌉ edges, and this bound is attained [5]. By Corollary 4.4 the bound applies to rigid graphs."
- **Counterexample: K_2.** It is rigid, because its only edge is horizontal or vertical, and it is S-prime under every definition in use. But it has 1 < ⌈3/2⌉ = 2 edges.
- The bound transfers to rigid graphs only for n ≥ 3.
- The first sentence is vacuous for n = 2, since no graph on two vertices lacks a matching cut. So "this bound is attained" is false for n = 2.
- Exhaustive check: the minimum numbers of edges of rigid graphs on n = 2, …, 6 vertices are 1, 3, 5, 6, 8, while the bound gives 2, 3, 5, 6, 8.

**(b) The paraphrase of [KLP 2002, Cor. 2] is false as written.** The sentence after Corollary 4.4 reads: "a connected graph with a matching cut is not S-prime".
- **Counterexample: K_2** again. It is connected, its single edge is a matching cut, and it is S-prime.
- According to the zbMATH review, KLP's Theorem 1 is stated for connected graphs on at least three vertices, so their corollary presumably has the same hypothesis.
- I could not verify the content of their Corollary 2: the review describes only Corollary 3. Please quote it accurately.

**(c) Corollary 4.4 is stated too narrowly.** It is stated only for G_k, but its proof is general, and Remark 4.5 (like the M1 sketch) needs the general form. The connectivity hypothesis in the proof is never used.

**Suggested fix.**
- Prove once: "A rigid graph on n ≥ 3 vertices has no matching cut, and hence has at least ⌈3(n−1)/2⌉ edges." Derive Corollary 4.4 from it.
- Add "on at least three vertices" to the KLP paraphrase.
- Write "attained for every n ≥ 3" in the BFP sentence.
- Nothing about G_k changes, since N(k) ≥ 3.

##### M3. Notation clash: C_k is the k-cycle, while C_d is the 2^d-vertex graph of Definition 3.1

**Where each meaning is used.**
- The introduction uses C_k and C_4 for cycles. Line 110 reads: "Already C_4 has infinitely many inequivalent U_S-realizations".
- Half a page later, §1.1 and Definition 3.1 (p. 6) define C_d as a 2^d-vertex spanning subgraph of Q_d. So C_4 has 16 vertices, and "C_2 is a 4-cycle".
- Cycles return in:
  - §1.5 ("the cycle C_{m+1}", pp. 4–5);
  - Proposition 9.2 ("the cycle C_k", p. 14);
  - the §9.2 text and the caption of Figure 4 ("the realization 0, 1, 1+t, t of C_4", p. 15);
  - §11.2 ("the cycle C_{m+1}", p. 18).

**Why it matters.** These are exactly the passages that contrast cycles with G_k, and G_k is itself built from C_a and C_b. A graph theorist reads C_d as a cycle by default.

**Suggested fix.** Keep C_k for cycles, which is standard, and rename the graphs of Definition 3.1, for example to D_d. Q_d and L are already taken.

##### M4. Terminology: "rigid" for S-prime

**Location:** §2.4 (p. 6), Theorem 1.1 (p. 2), Remark 4.3 (p. 9), Remark 4.5 (p. 10), abstract.

**What is wrong.**
- "Rigid graph" already has several established meanings in graph theory: generic (bar-and-joint) rigidity, as for Laman graphs; asymmetric graphs; and rigid graphs in the homomorphism sense.
- Remark 4.5 and §1 discuss "sparse rigid graphs" and minimum edge counts, so readers will think of the Laman count 2n − 3.
- The stated reason, avoiding a clash with the set S of primes, is weak. "S-prime" is the established term in a literature of about 25 years (KLP 2002, Brešar 2004, HOS 2012, Hellmuth 2013), and the literature relevant to M1 can only be found under that name.

**Suggested fix.**
- Use "S-prime" throughout, with a one-line remark that its S has nothing to do with the set of primes. Failing that, use "product-rigid" or "rook-rigid".
- Quote the KLP definition verbatim in Remark 4.3 (see m5).

##### M5. How the title, abstract and §1 frame the graph-theoretic results

**Location:** title, running head, abstract, Theorem 1.1 (p. 2), §1.5 (p. 4).

**(a) Series-parallelness is unused.** No proof uses series-parallelness, tree-width ≤ 2, the absence of K_4 minors, or 2-connectedness. Only rigidity, the route structure and the potential lemma are used.
- The paper itself lists the series-parallel structure among the things that are not formalized (§1.4 and §10.4).
- Yet "series-parallel" appears in the title, the running head and the abstract, which suggests it matters.
- Either give it a role (the minimality proof in M1 is a natural one) or remove it from the title.
- Rigidity alone already implies 2-connectedness for n ≥ 3. A graph with a cut vertex c has a non-collinear rook embedding: put c and one side on a row, and the other side on the column through c.

**(b) "A single … graph".** The title's "single graph" is explained only in §1.5 item (1): independent of S, and good for all lengths 2, …, k at once. Since G_k depends on k, say this in the abstract.

**(c) "The property of the graph behind this is rigidity" (§1.5, item (2)).** This wording suggests a characterization. The paper only shows that rigidity, together with the route structure, is *sufficient* for direction (b), not that it is necessary; the cycle example shows only one way to fail. Rephrase, for example as "the graph property that makes direction (b) work".

**(d) Theorem 1.1 is imprecise.** It says "series-parallel" without a definition. State that G_k is two-terminal series-parallel with terminals o and ℓ; for 2-connected graphs this is equivalent to having no K_4 minor.

#### 4. Minor issues

**m1. Proof of Lemma 4.1(b) (p. 9).**
- *What the proof says.* In the cases "ss′ vertical, t′t horizontal" and "ss′ horizontal, t′t vertical" it argues: "If x(t′) ≠ x(s), then … contradicting (∗). So x(t′) = x(s)".
- *Why this is misleading.* If x(s) = x(t) and t′t is horizontal, injectivity forces x(t′) ≠ x(t) = x(s). So the "if" condition always holds, and both cases are as impossible as the fourth one. The argument is valid, but its conclusion is vacuous.
- *Cleaner proof.*
  - If t′t were horizontal, (a) for L_0 (bottom s, top t′) would put a vertex of L_0 at (x(s), y(t′)) = (x(t), y(t)) = π(t).
  - If ss′ were horizontal, (a) for L_1 (bottom s′, top t) would put a vertex of L_1 at (x(t), y(s′)) = π(s).
  - Both contradict (∗), so both switch edges are vertical, and (b) for the two layers finishes the proof.

**m2. Proof of Lemma 3.5 (p. 7).** "This gives (ii) once (i) is known": (ii) already follows from the first sentence (each edge changes one coordinate from 0 to 1), so (i) is not needed. It is also worth saying that the orientation strictly increases the Hamming weight, so directed walks are paths.

**m3. Proposition 3.7(ii) (p. 8).** "Arm edges change one coordinate of a cube, so a triangle would have to use the closing edge" should say that all arm edges are edges of Q_{k−1} on {0,1}^a × {0,1}^b, which is bipartite. One could add that G_k is bipartite iff k is even: route cycles have length k, and for even k the closing edge joins the two colour classes. I checked this for k ≤ 14.

**m4. Proposition 3.7(iii) (p. 8).**
- "By Lemma 3.5(i), C_d = (C_{d−1}·e) ∥ (e·C_{d−1})": this follows directly from Definition 3.1. Lemma 3.5(i) is about routes.
- "Series-parallel networks in this sense go back to Duffin": Duffin's own reference list (Crossref metadata) includes earlier work on counting two-terminal series-parallel networks, so the attribution is inaccurate.
  - From general knowledge, not verified here: the history goes back to MacMahon (1892) and Riordan–Shannon (1942).
  - Duffin 1965 is the standard reference for the forbidden-K_4 characterization and could be cited directly for "no K_4 minor".
- The tree-decomposition argument is correct. I checked the subtree property at the series and parallel steps.

**m5. Remark 4.3 (p. 9).** Whether "rigid ⇔ S-prime" holds depends on the definition of S-prime.
- Under the paper's paraphrase (no representation as a subgraph of a product whose two projections both have at least two vertices), it holds for *all* graphs, so the restriction "for graphs with at least two vertices" is unnecessary.
- Under the formulation "whenever G is a subgraph of a nontrivial product, it is a subgraph of a factor" (the gloss in the abstract of Hellmuth 2013), it fails for 2K_1. 2K_1 is S-prime in that sense, because every nontrivial factor has two vertices, but it is not rigid.
- In both versions it holds for connected graphs. For a connected graph, a non-collinear rook embedding cannot have an injective projection, since that would force all edges into the other direction.
- Write "for connected graphs" and quote KLP's definition verbatim.

**m6. Remark 4.5 and §1.5: the graphs A_n (pp. 4, 10).**
- **(i)** KLP's Theorem 6 says *basic* S-prime (see M1).
- **(ii)** "From their description one checks that A_3 = K_{2,3} = G_4 and A_4 ≅ G_5": give the check. A cleaner argument that does not depend on KLP's figure:
  - Among all graphs with 5 vertices and 6 edges, the only S-prime one is K_{2,3} = G_4.
  - Among all graphs with 7 vertices and 9 edges, the only S-prime one is G_5.
  - Hence any S-prime graph with A_4's parameters is isomorphic to G_5.
- **(iii)** "The graphs G_3, G_4 and G_5 are S-prime graphs from the work of KLP" (§1.5): give the location for G_3 = K_3, or drop it.
- **(iv)** The argument for k ≥ 6 is correct: the maximum degree of G_k is deg o = k − 1, while n = (N+1)/2 = 2^{a−1} + 2^{b−1} > k − 1 for k ≥ 6. I also checked that the degree sequence of G_5 matches A_4's description.

**m7. Remark 4.5: the BFP bound (p. 10).**
- The attribution of ⌈3(n−1)/2⌉ to BFP 2012 is correct; their abstract says they prove it.
- According to the same abstract, they also characterize the extremal graphs, by operations starting from a single vertex. Since G_k is extremal, it would be natural to say how it arises.
- Also say that extremality does not imply S-primeness. The bowtie (5 vertices, 6 = ⌈3·4/2⌉ edges) has no matching cut but has a cut vertex, so it is not S-prime. Exhaustive counts of minimum matching-immune graphs:

  | vertices | isomorphism classes | of which S-prime |
  |---|---|---|
  | 5 | 2 | 1 |
  | 6 | 6 | 3 |
  | 7 | 5 | 1 (namely G_5) |

**m8. Proposition 9.2, the §9.2 text and the introduction (pp. 2, 14–15).**
- **(i)** For C_4 the hypothesis 2 ∈ S is unnecessary.
  - 0, 1, 1+t, t is a U_S-realization for every t ∈ U_S \ {±1}.
  - With S = {3} and t = 3^m, the ratio of edge differences is 3^m, which is unbounded. For example, m = 5 gives 0, 1, 244, 243.
  - So "whenever 2 ∈ S" (introduction, p. 2) understates the phenomenon: any nonempty S works.
- **(ii)** "Of unbounded height" (p. 2): the height of a realization is not defined. Say "with ratios of edge differences of unbounded height".
- **(iii)** "And such splittings exist" (p. 15) holds only for degenerate realizations. If the cyclic differences form a nondegenerate zero sum, there is no such splitting.
- **(iv)** "This already happens for G_4 = K_{2,3} (Proposition 9.1(ii))": 9.1(ii) only shows that at most one of the three 4-cycles is degenerate, and one of those three cycles (o, m_1, ℓ, m_2) is not a route cycle. Give an explicit example:
  - U = U_{{2}}, with f(o) = 0, f(a_1) = 1, f(a_2) = 4, f(ℓ) = 3, f(r) = 2;
  - this is a U-realization of G_4;
  - the route cycle o → a_1 → ℓ → r → o has differences (1, 2, −1, −2), which is degenerate;
  - the other route cycle has differences (4, −1, −1, −2), which is nondegenerate.
- **(v)** Proposition 9.2 itself is correct. See Section 6 for what I checked.

**m9. Figures.**
- **Figure 2 (p. 6)** matches Definition 3.1: the layers, the switch edges 000–100 and 011–111, and the dotted missing cube edges 001–101 and 010–110. The caption says blue marks "switch edges, which change the first coordinate". The C_1 edge is blue, which fits the second half of that phrase but not Definition 3.1, which defines switch edges only for d ≥ 2. This is harmless, but "edges that change the first coordinate" would be consistent.
- **Figure 3 (p. 7)** matches Definition 3.3; I traced every edge.
  - The caption does not say what the blue edges are.
  - The G_6 drawing is hard to read. Its C_3 arm uses two overlapping squares, a projection different from Figure 2. An edge of L_0 crosses an edge of L_1 twice at points that are not vertices (A010–A011 crosses A100–A110, and A001–A011 crosses A100–A101).
  - Suggestion: use the projection of Figure 2, and highlight one route cycle of length 6, which would illustrate Lemma 3.5 at a glance.
- **Figure 4 (p. 15)** is correct. The map (g, f − g) gives (0,0), (1,0), (1,t), (0,t), with red edges horizontal and blue edges vertical.
  - The labels −1 and −t presuppose the cyclic orientation 0 → 1 → 1+t → t → 0, which is not shown. Add arrows or vertex labels in the right-hand panel.

**m10. Accuracy of §11.3 (p. 18).**
- **(i)** According to the zbMATH summary, Brešar 2000 characterizes S-prime graphs of connectivity 2. The 2004 paper, as far as I could see, characterizes *basic* S-prime graphs of connectivity 2. Say precisely which result is meant.
- **(ii)** "Klavžar and Peterin characterized subgraphs of Hamming graphs": their abstract (Crossref/OpenAlex) speaks of subgraphs, induced subgraphs and isometric subgraphs, via embeddings into products of quotient graphs. Every graph is a subgraph of a complete graph, which is itself a Hamming graph, so say what is characterized.
- **(iii)** A possible remark. Lemma 4.1(b) directly shows that C_d + 0^d1^d is S-prime: if the added edge is vertical, then x(s) = x(t), so x is constant. This graph meets the BFP bound exactly on an even number of vertices: 3·2^{d−1} − 1 = ⌈3(2^d − 1)/2⌉ edges on 2^d vertices.
  - I confirmed both facts by exhaustive search for d = 2, 3, 4.
  - HOS 2012 shows, by its title, that diagonalized Cartesian products of S-prime graphs are S-prime. I did not read it and do not know whether its "diagonalized hypercube" is Q_d + 0^d1^d. If it is, C_d + 0^d1^d is a much sparser S-prime spanning subgraph of it.

**m11. The design of G_k (§1.1, §3; relevant to Question 12.1).**
- The one-arm graph C_{k−1} + 0^{k−1}1^{k−1} also has route cycles of exactly k edges and is rigid by Lemma 4.1(b). Its route cycles span its cycle space (the analogue of Lemma 3.6(ii)); I checked this for k ≤ 9.
- But it has 2^{k−1} vertices, against N(k) < 2^{k/2+1} for G_k.
- One sentence explaining that two arms halve the exponent, and why C_d is used rather than Q_d (sparsity, Remark 3.8), would help. I did not check whether the rest of the transfer (Sections 5–7) works for the one-arm graph.

**m12. Proof of Corollary 4.4 (p. 10).**
- Connectivity of G is not used. For disconnected graphs the empty cut is a matching cut, and the argument works anyway.
- "The first [coordinate] is not constant either, since otherwise |V_1| = |V_2| = 1" is correct but deserves a line: if |V_1| = 1, at most one vertex of V_2 is matched, and any unmatched vertex of V_2 contributes a new first coordinate.

#### 5. Typos and wording

- **p. 6, proof of Lemma 3.2:** "realise"; elsewhere the paper writes "realize", "realization" and "formalized".
- **p. 8, proof of Lemma 4.1, case d = 1:** "Both cases cannot occur at once" → "The two cases cannot both occur".
- **pp. 2, 4, 8, 10 and Figure 3:** use ≅ consistently in "A_3 = K_{2,3} = G_4" and "G_4 = K_{2,3}", or say once that "=" means a fixed labelling.
- **p. 6, Definition 3.4:** "a directed path … that follows the orientation" is redundant.
- **§2.4 vs §4:** rook embeddings are written π = (π_1, π_2) in §2.4 but π = (x, y) from Lemma 4.1 on; unify.
- **p. 2, Theorem 1.1:** "series-parallel" → "two-terminal series-parallel (with terminals o and ℓ)".
- **p. 8:** "go back to Duffin" → "were characterized by Duffin" (see m4).
- **p. 10, Remark 4.5:**
  - "and this bound is attained" → "and it is attained for every n ≥ 3";
  - "consisting of a vertex of degree n, …" → "with one vertex of degree n, n vertices of degree 2 and n − 2 vertices of degree 3".
- **p. 15:** "and such splittings exist" → "and for degenerate realizations, such as those of Proposition 9.2, such splittings exist".
- **Figure 3 caption:** add "switch edges in blue".
- **Abstract:** "every injective drawing of G_k in a grid with only horizontal and vertical edges" → "every injective placement of the vertices of G_k in a grid such that adjacent vertices share a row or a column". In graph drawing, a "drawing" usually forbids edges passing through vertices, which would weaken the statement.

#### 6. What I checked in detail

##### By hand, line by line

- **Definitions 3.1 and 3.3; Lemma 3.2:** both parts; a + b = k − 1, a ≥ b ≥ 1, and the formulas for N and M.
- **Lemma 3.5:** all parts and the consequence for route cycles. Route cycles are simple because the arms meet only in o; they are induced cycles.
- **Lemma 3.6:** both parts, including the computation of δg(s_1) and the closing-edge identity.
- **Proposition 3.7:**
  - the counts;
  - K_{2,3} with the stated parts;
  - triangle-freeness;
  - the series-parallel expressions;
  - the tree-decomposition induction, with the subtree property at the series and parallel steps;
  - tree-width ≤ 2 ⇒ no K_4 minor;
  - the 2-connectivity argument.
- **Lemma 4.1:** the base case, all four cases of (b) (see m1), all four cases of (a), and every use of (∗).
- **Theorem 4.2:** both cases. The proof is complete.
- **Remark 4.3:** the correspondence between subgraphs of H_1 □ H_2 and rook embeddings into K_X □ K_Y, in both directions.
- **Corollary 4.4:** injectivity, the edge types and non-collinearity of the constructed embedding.
- **Remark 4.5:** the arithmetic of the degree argument.
- **Proposition 9.2 and the §9.2 discussion.**
- **Figures 2–4:** checked against the TikZ sources and against the PDF rendered at 300 dpi.

##### By computer

All checks use Python 3 with the standard library only, run with `python3 -I`. The scripts are in scratch_B: gk.py (builders written directly from Definitions 3.1 and 3.3), check_structure.py, rigid.py, rigid_big.py, corner.py, corner5.py, minimal.py, minimal_bfp.py, phi_all_subgraphs.py, small_rigid.py, bfp_vs_rigid.py, matchcut.py, cd_plus_st.py, prop92.py and extra_checks.py.

**Method for rigidity.**
- A rook embedding colours each edge H or V; the colour is unique by injectivity.
- For a given colouring, the canonical map v ↦ (V-component of v, H-component of v) is itself a rook embedding, and every embedding with that colouring is a coarsening of it.
- So a graph is rigid iff every colouring with an injective canonical map has a collinear canonical map.
- The search runs over colourings, pruning collisions, which persist when edges are added.
- The corner-lemma check also handles coarsenings exactly.

| Check | Range | Result |
|---|---|---|
| \|E(C_d)\| = 3·2^{d−1} − 2; every edge changes one coordinate, oriented 0→1; all coordinates occur; maximum degree d at bottom and top | d ≤ 10 | OK |
| N(k), M(k) = 3(N−1)/2, N odd; arms meet only in o | 3 ≤ k ≤ 24 | OK |
| deg o = k − 1 = maximum degree; deg ℓ = a + 1; deg r = b + 1; degree-2 vertices independent for k ≥ 4 | k ≤ 14 | OK |
| one triangle for k = 3, none for k ≥ 4; bipartite iff k even; 2-connected; no K_4 minor | k ≤ 14 | OK |
| exactly 2^{k−3} route cycles, each simple with k edges, together covering all vertices and all edges | k ≤ 14 | OK |
| route-cycle vectors have rank M − N + 1, i.e. they span the cycle space (equivalent to Lemma 3.6(ii)) | k ≤ 11 | OK |
| rigidity of G_k, exhaustive with pruning | 3 ≤ k ≤ 9 | **rigid** (k = 8: 1.5 s; k = 9: 101 s) |
| Lemma 4.1(a) and (b), including coarsenings, exhaustive | d ≤ 5 | **no failures** (2, 4, 20, 724, 1,045,460 injective colourings for d = 1, …, 5) |
| no matching cut, brute force | 3 ≤ k ≤ 8 | OK |
| every proper subgraph H with at least one edge has 2e − 3v + 3 ≤ −1 (all 2^M − 2 proper nonempty edge sets) | 3 ≤ k ≤ 7 | OK; maximum −1 |
| same for all induced subgraphs on proper W with minimum degree ≥ 2 (which suffices); no G_k − e is rigid | k = 8 (rigidity of G_k − e: 4 ≤ k ≤ 8) | OK; maximum −1, attained by 4-cycles; so G_k is basic S-prime for k ≤ 8 |
| S-prime graphs with (n, m) = (5, 6) and (7, 9), up to isomorphism | — | unique: K_{2,3} = G_4, and G_5 (46,830 labelled 2-connected candidates for (7, 9)) |
| minimum number of edges: rigid graphs vs matching-immune graphs | 2 ≤ n ≤ 6 | rigid: 1, 3, 5, 6, 8; matching-immune: none for n = 2, then 3, 5, 6, 8 |
| minimum matching-immune graphs: total / S-prime | n = 5, 6, 7 | 2/1, 6/3, 5/1 |
| C_d + 0^d1^d is S-prime with exactly ⌈3(n−1)/2⌉ edges | d = 2, 3, 4 | OK |
| one-arm graph C_{k−1} + 0^{k−1}1^{k−1}: route cycles have k edges and span the cycle space | 3 ≤ k ≤ 9 | OK |
| explicit degenerate route cycle in a U_{{2}}-realization of G_4 (m8(iv)) | — | confirmed |
| Proposition 9.2: distinct values; difference list as printed; all differences ±2^j; height ≥ 2^m; the rook embedding valid and non-collinear | 4 ≤ k ≤ 15, k−3 ≤ m ≤ k+7 | OK; the embedding formula degenerates at k = 3, as expected |

**Long runs that did not finish.**
- Rigidity of G_10 (N = 47, M = 69): stopped after 30 minutes without a result. Extrapolating from k = 8 and 9, it would need about 2 hours.
- C_5 + 0^5 1^5: hit the 20-minute time limit. Lemma 4.1(b) settles it for all d anyway.

**Sanity tests of my checkers.**
- Rigidity checker: rigid for K_2, K_3, K_4, K_4 − e and K_{2,3}; not rigid for 2K_1, the cycles of lengths 4 and 5, the house, the prism, C_2 and C_3.
- Corner checker: detects the expected failures on a path with two edges and on a 6-cycle with opposite terminals.
- Matching-cut checker: finds a cut for K_2, the 4-cycle and the prism; finds none for K_3, K_{2,3} and the bowtie.

##### Literature consulted

I used only public metadata, abstracts and reviews, and downloaded no PDFs.
- **Hellmuth 2013** (arXiv:1205.0991, abstract): recognizing S-prime graphs is coNP-complete; cites KLP's path-colouring characterization. The paper's citation is correct.
- **KLP 2002** (zbMATH review, Zbl 0997.05085):
  - definition: not a nontrivial subgraph of a product;
  - Theorem 1: connected graphs on at least three vertices;
  - Corollary 3 is described;
  - basic S-prime graphs as in Lamprey–Barnes;
  - Theorem 6: A_n is basic S-prime for n ≥ 3, and A_3 = K_{2,3};
  - the review does not describe Corollary 2 or the structure of A_n.
- **Brešar 2000, ENDM 5, 42–45** (zbMATH document id 6600251): characterization of S-prime graphs of connectivity 2; "simple" S-prime graphs; an "extension" concept.
- **Brešar 2004:** Crossref and OpenAlex metadata, with no abstract. The content statement in M1 comes from a web-search rendering of a catalogue record.
- **Lamprey–Barnes 1981** (Zbl 0468.05063): no review text; keywords include "quasi-prime graphs". Consistent with the paper.
- **Lamprey–Barnes 1995** (Zbl 0904.05075): basic quasiprimes and generation rules. Not cited by the paper.
- **BFP 2012** (OpenAlex abstract): the bound is proved and tight, and the extremal graphs are characterized constructively. The attribution is correct.
- **Klavžar–Peterin 2005** (Crossref/OpenAlex abstract): consistent with the paper.
- **Duffin 1965** (Crossref metadata and reference list): bibliographic data correct.
- **HOS 2012:** title and journal only.

#### 7. What I did not check

- **Full texts.** I could not access KLP 2002, Brešar 2000/2004, Lamprey–Barnes 1981/1995, HOS 2012 or Klavžar–Peterin 2005, and I downloaded no PDFs. In particular I could not verify:
  - [KLP 2002, Cor. 2];
  - KLP's description of A_n beyond its counts and A_3 = K_{2,3};
  - the precise meaning of "nontrivial subgraph" in KLP;
  - the statement of Brešar's characterization and his families;
  - the definition of diagonalized products in HOS 2012.
- **Diestel, Chapter 12:** section numbers not checked; the two facts used are standard.
- **The Lean formalization,** including whether Corners.corner_lemma and Corners.sparse_prime state Lemma 4.1 and Theorem 4.2 faithfully.
- **Sections 5–8 and §9.1,** beyond their use of Sections 3–4.
- **Rigidity for k ≥ 10 by computer.** For larger k I rely on the hand-checked proof, together with the exhaustive check of the corner lemma for d ≤ 5, which covers both arms for k ≤ 11.
- **The basic-S-primeness sketch in M1** is my own. I checked its conclusion by computer for k ≤ 8 but have not written it out in full detail.


### Referee report C: formal verification

Simulated internal referee report on the frozen review copy `the round-1 review copy/main.tex` and `main.pdf`. For the abstract, §1.4, §10, Table 1 and Appendix A, the PDF text agrees with the tex. Scope: only the claims about the Lean formalization. Date: 12 December 2026.

#### Summary

The Lean development is sound and builds as described.
- **Build:** on byte-identical copies, the 21 modules and the audit file compile with Lean 4.24.0, with warnings treated as errors, in about 10 s per script.
- **Hygiene:** none of the 22 files contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `opaque`, `partial` or `set_option`.
- **Axioms:** every Table 1 declaration depends on at most `propext`, `Classical.choice` and `Quot.sound`. `corner_lemma`, `sparse_prime` and `rigid` depend on no axioms.
- **Statements:** the headline statements are faithful:
  - Theorem 1.2(a),(b) for arbitrary admissible U, with the stated constants;
  - Corollary 1.3 (i)⇔(ii);
  - Corollary 1.4, with exactly the palettes and tests of §8;
  - Lemma 4.1 and Theorem 4.2;
  - the vertex and edge counts of Theorem 1.1.
- **Graph:** the formal edge list `arcs k` coincides with an independent implementation of Definitions 3.1 and 3.3 for k = 3..10, orientation included.
- **Transliteration:** the ASCII block in §10.3 is token-identical to the source.

The problems are in how the formalization is presented:
1. 26 of the 28 identifiers in Table 1 are not Lean names.
2. The audit file does not contain the lemmas that §1.4 and §10.2 attribute to it (for `QUnits`, `Supported` and `sUnits`). `main_transfer` is not stated without the auxiliary predicates.
3. The rows for Lemmas 3.5/3.6 and Lemma 5.3 cite declarations that prove something narrower or different.
4. Appendix A cannot be followed from the repository: there is no `paper/`, no `checks/` and no toolchain pin, and the development does not build with Lean 4.33.1. The scripts also do not enforce the hygiene claims of §10.1.

All four can be fixed without new mathematics. The two missing audit lemmas took about 35 lines in a scratch file.

#### Overall assessment

**Formal content.** It is correct and matches the claims for the main results. As the paper says, the finiteness theorems are not formalized, and Corollary 1.4 is presented honestly as a conditional conversion.

**Presentation of the formalization.** It is not yet adequate:
- readers cannot look up the cited names;
- two audit claims are overstated;
- some Table 1 rows claim more than the cited declarations prove;
- the reproduction recipe fails from a clean checkout.

**Recommendation for Section 10 and Appendix A:** major revision of the presentation and reproducibility; no change to the formal mathematics. None of the issues affects the truth of a main formal theorem.

#### Build results

**Environment.** macOS (Darwin 27.2.0, arm64). `~/.elan/toolchains/leanprover--lean4---v4.24.0/bin` was first on `PATH`; `lean --version` reported `Lean (version 4.24.0, arm64-apple-darwin23.6.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)`.

**Layout and copies.**
- Working layout: `(private scratch directory of referee C, not published)` with `checkpoint-2026-12-11/` and `paper/lean/` side by side.
- The copies are byte-identical to the originals (SHA-256).
- The 21 checkpoint `.lean` files and `verify_lean.sh` match the repository's `experiments/009/SHA256SUMS`, and the clone's working tree equals HEAD `dc7cc26` for this directory.
- The review copy of Audit.lean has 497 lines and SHA-256 `8a4ba1d00a896fce…`.
- `TMPDIR` pointed into `scratch_C/tmp`.

| Command (run from) | Result | Time |
|---|---|---|
| `sh verify_lean.sh` (checkpoint copy) | exit 0. 21 modules, no warnings or errors. Prints 24 `#print axioms` lines: `corner_lemma` and `sparse_prime` have none; the other 22 have `[propext, Classical.choice, Quot.sound]` | real 9.24 s, user 9.18 s, sys 2.35 s |
| `sh lean/verify_audit.sh` (paper copy) | exit 0. Prints 10 `#print axioms` lines: `rigid` has none; `vertex_count`, `vertexList_nodup`, `edge_formula` and `arcs_nodup` have `[propext, Quot.sound]`; `qnear_iff`, `qminimal_iff`, `sparse_asymm`, `all_lengths_conventional` and `main_transfer` have all three | real 9.93 s, user 10.21 s, sys 2.51 s |

**Additional runs.**
- **Probe files** (`scratch_C/build/Probe1.lean`, `ProbeGraph.lean`, `ProbeVacuity.lean`, `ProbeAuditSupplement.lean`): elaborated types of all cited declarations, and `#print axioms` for 54 declarations.
- **`-DautoImplicit=false -DrelaxedAutoImplicit=false`:** all 22 files compile. `autoImplicit` is on by default in this setup (I checked), so this run shows that no statement depends on an accidentally introduced variable.
- **Lean 4.33.1** (already installed; nothing was downloaded): the build fails in the first module.
  - `Bridge.lean:49:17: error: unsolved goals … ⊢ (b, t) = (b, t)`, from a change in `simp` behaviour.
  - `Bridge.lean:295:17: error: List.Sublist.cons₂ has been deprecated`, with related errors at lines 326, 331 and 343 because the constructor is now called `cons_cons`.
- **Script safeguard:** `lean -DwarningAsError=true` rejects a file containing `sorry` (exit 1). It accepts a file containing `axiom cheat : False` and a theorem that uses it (exit 0).

**`#print axioms`** (54 distinct declarations):

| Axioms | Declarations |
|---|---|
| none | `corner_lemma`, `sparse_prime`, `rigid` |
| `propext` | `sparse_irrefl`, `corner_read` |
| `propext, Quot.sound` | `vertex_count`, `vertexList_nodup`, `edge_formula`, `arcs_count`, `arcs_nodup`, `integrate`, `switches_ok`, `switch_count`, `pool_length`, `read_all` |
| `propext, Classical.choice, Quot.sound` | `height_through`, `main_transfer`, `rational_equation_to_graph`, `rational_graph_to_equation`, `rational_equivalence`, `fixed_iff`, `fixed_transfers`, `all_lengths`, `all_lengths_conventional`, `arcs_complete`, `sparse_asymm`, `padding`, `placement`, `collision`, `sparse_recovery`, `gap_balance`, `graph_to_short`, `graph_to_equation`, `equation_balance`, `equation_to_graph`, `height_equivalence`, `route_spec`, `route_balance`, `monochrome`, `qnear_iff`, `qminimal_iff`, `unit_correct`, `exact_transfers`, `exact_S_unit_transfers`, `finite_transfers`, `candidates`, `list_transfers`, `term_correct`, `graph_correct`, `vertexList_all`, `generic_bound`, `short_bound`, `chain_bound`, `read_graph` |

The §10.1 claims therefore hold: the main theorems use only the three standard axioms, and the corner lemma and rigidity use none.

**Hygiene search** over all 22 files (21 checkpoint files plus Audit):
- **Zero hits:** `sorry`, `admit`, `axiom`, `native_decide`, `decide :=`, `unsafe`, `implemented_by`, `opaque`, `partial`, `set_option`, `noncomputable`, `macro`, `syntax`, `elab`, `notation`, `attribute`/`@[`, `#exit`, `#guard_msgs`, `debug.`, `skipKernel`, `ofReduceBool`, `run_cmd`, `initialize`, `universe`, `export`.
- **`extern`:** never occurs as a word. The substring appears only in "external", in a comment (Filters.lean:70).
- **`instance`:** one, `DecidableEq (Nodes k)` by `infer_instance` (Decode.lean:97).
- **Well-founded recursion:** occurs only in theorems (`shrink`, `normalize_gap`, `gap_balance`, `equation_balance`).
- **Namespaces:** only `Bridge` and `Bridge.Rename`.
- **Characters:** no tabs, carriage returns, homoglyphs or invisible characters.
- **Smoke.lean:** its 18 `#guard` checks evaluate compiled code. They are tests, not proofs.

#### Table 1, row by row

**Names.** Every name was checked with `import Audit`. 26 of the 28 fail with "Unknown identifier". Only `Bridge.padding` and `Bridge.placement` resolve, because for them file and namespace coincide. `open Bridge` cannot help, because no namespace `Main`, `Audit`, `Corners`, … exists. Each cited declaration does exist as `Bridge.<name>` in the file its prefix names. See `scratch_C/logs/resolve_as_printed.log` and `file_check.log`.

| # | Paper statement | Cited | Verdict | Reasons |
|---|---|---|---|---|
| 1 | Thm 1.2(a), admissible U | `Main.height_through`; `Audit.main_transfer` | **Accurate** in content; names do not resolve | `height_through`: `2 ≤ j → j ≤ k → 0 < N → FixedBound S k N → QEqBound S j ((4^j*(4*N))^j)`. `FixedBound S k N` means: every injective `f : Nodes k → ℚ` with all `Sparse` differences in U has all pairs of edge differences `QNear N`. 4^j·4N = 4^{j+1}B. Read through `qnear_iff` and `qminimal_iff`, this is the paper's statement. |
| 2 | Thm 1.2(b), admissible U | `Equivalence.rational_equation_to_graph` with `Fixed.fixed_iff`; `Audit.main_transfer` | **Accurate** | It concludes `QGraphBound S k ((4*N)^edgeCount k)`, which quantifies over all arms of lengths k/2 and (k−1)/2. `fixed_iff` specialises this to G_k. `edgeCount k` = M(k) follows from `arcs_count`, `arcs_nodup`, `arcs_complete`, `sparse_asymm` and `edge_formula`. |
| 3 | Thm 1.2 for U_S, j = k | `Fixed.fixed_transfers` | **Accurate** | Holds for any `S : List Nat` with `2 ∈ S`; no primality is needed. Redundant given rows 1 and 2. |
| 4 | Cor 1.3 (i)⇔(ii) | `Equivalence.rational_equivalence` | **Accurate; citation incomplete** | The statement is `(∃ N > 0, QEqBound S k N) ↔ (∃ M > 0, QGraphBound S k M)`. Reading it as a statement about G_k needs `fixed_iff`, which this row does not cite. Part (iii) is not stated anywhere, although it follows from `height_through`. |
| 5 | Cor 1.4 | `Main.all_lengths`; unfolded: `Audit.all_lengths_conventional` | **Accurate** (conditional) | `solveTerms` and `solveGraph` are Φ_j and Ψ of §8 exactly (see "Specific checks requested"). No instance of `GraphInput`/`EqInput` is established formally (Minor 1). |
| 6 | counts in Thm 1.1 | `Audit.vertex_count`, `Arcs.arcs_count`, `Audit.edge_formula` | **Accurate but incomplete** | `vertex_count` is the length of the audit's own `vertexList k`. That this list is V(G_k) needs `vertexList_all` and `vertexList_nodup`, which exist but are not cited. `arcs_count` needs the lemmas of row 7. |
| 7 | edge list of G_k | `Arcs.arcs_complete`, `Audit.arcs_nodup`, `Audit.sparse_asymm` | **Accurate** | `sparse_irrefl` belongs here as well. I confirmed independently that `arcs k` is G_k of Definition 3.3, orientation included, for k = 3..10 (`scratch_C/logs/compare_graph.log`). |
| 8 | Lemma 4.1 | `Corners.corner_lemma` | **Accurate** | Proved for every d ≥ 0 and all `X Y : Type`. No axioms. |
| 9 | Thm 4.2 | `Corners.sparse_prime`; `Audit.rigid` | **Accurate** | `rigid`: if `(f,g)` is injective and every `Sparse` edge keeps `f` or `g`, then `f` or `g` is constant. This is "every rook embedding is collinear", proved for all k. No axioms. |
| 10 | Lemma 5.2 | `Bridge.padding` (integer form) | **Accurate as labelled** | `padding : u % 2 = 1 → Minimal (u :: xs) → length ∧ Minimal (u :: pad u xs d) ∧ (Sep xs → Sep (pad u xs d))`. Oddness is the integer convention disclosed in §10.2. `u :: pad u xs d` is 2^d·spl_d(x) with the tail reordered as (u, 2u, …, 2^{d−1}u, 2^d·x). Nondegeneracy is assumed for part (b) too; this is harmless, because a zero sum whose tail has distinct subset sums is automatically nondegenerate. Membership in U is the separate, uncited `Recovery.pad_closed`. |
| 11 | Lemma 5.3 | `Bridge.placement`, `Recovery.sparse_recovery` | **Overstated** | See Major issue 3. In short: `placement` needs an odd head, which Lemma 5.3 does not, and states its edge clause over W_k. The final sentence of 5.3 corresponds to the uncited `read_all`, and only up to sign. `sparse_recovery` is a padded variant that needs 2U ⊆ U. |
| 12 | Lemma 6.1 | `Transfer.gap_balance` | **Accurate (integer form)** | Stated for integer `Units`/`GraphBound`. `Gap U C l` says the red set is C-closed, and C_n = 4^n·4N = 4^{n+1}B. The integer form is disclosed in §10.2 but not marked in this row. |
| 13 | Lemma 7.1 | `Balance.equation_balance` | **Accurate (integer form)** | C = 4N, as in the paper. The integer form is not marked in the row. |
| 14 | Lemmas 3.5, 3.6 | `Routes.route_spec`, `Routes.integrate`, `Converse.route_balance` | **Overstated** | See Major issue 3. |
| 15 | Lemma 2.1(iii) | `Audit.qnear_iff` | **Accurate** | `x ≠ 0 → y ≠ 0 → (QNear N x y ↔ (x/y).num.natAbs ≤ N ∧ (x/y).den ≤ N)`, i.e. H(x/y) ≤ N. Parts (i) and (ii) are not formalized for ℚ and are not listed in §10.4. |
| 16 | nondegeneracy | `Audit.qminimal_iff` | **Accurate** | `QMinimal xs ↔ xs.sum = 0 ∧ ∀ ys, ys.Sublist xs → ys ≠ [] → ys.length < xs.length → ys.sum ≠ 0`. Sublists are position sets, so repeated values are handled correctly. |
| 17 | membership in U_S | `Smooth.unit_correct` | **Accurate** | `Primes S → (unitTest S q = true ↔ Supported S q)`. That `Supported S` = U_S is not audited (Major issue 2); I proved it in a scratch file. |

#### Major issues

##### 1. Table 1 identifiers are not Lean names

**Location:** Table 1 (main.tex l. 1261–1289; PDF p. 16).

**What is wrong:**
- Every file opens `namespace Bridge`, including Audit.lean (line 24).
- The prefixes `Main.`, `Audit.`, `Corners.`, `Equivalence.`, `Fixed.`, `Arcs.`, `Recovery.`, `Transfer.`, `Balance.`, `Routes.`, `Converse.` and `Smooth.` are file names, and this convention is never explained.
- The convention is also inconsistent: `Bridge.padding` is both a file name and the real namespace.

**Evidence:** with `import Audit`, `#check @Main.all_lengths` gives `error(lean.unknownIdentifier): Unknown identifier 'Main.all_lengths'`. The same happens for 25 more of the 28 names. The declarations exist as `Bridge.all_lengths` (Main.lean:13), `Bridge.main_transfer` (Audit.lean:470), and so on.

**Suggested fix:** print fully qualified names (`Bridge.all_lengths`) with the file in a separate column, or give each file its own namespace. Either way, state the convention. A reader should be able to paste `#check @<name>` and get the statement.

##### 2. The audit file does not prove what §1.4 and §10.2 say it proves

**Location:**
- §1.4, l. 296–298: "for the auxiliary definitions also by additional formal lemmas".
- §10.2, l. 1257–1259: "The audit file proves that these definitions agree with the conventional ones, as indicated. It also restates the main results without the auxiliary predicates."

**What is wrong:**
- **Missing audit lemmas.** §10.2 lists six bullets. Audit.lean has no lemma for three of them:
  - `QUnits` against admissibility (−U = U, 2U = U);
  - `Supported S` against U_S;
  - `sUnits S h` against U_S.
- **`Vertex`/`Sparse` are only partly audited.** The audit proves counts and edge-list properties, but nothing that connects `Sparse` to Definition 3.3. That connection holds by transcription, which I checked by reading and by computation for k ≤ 10.
- **`main_transfer` is not unfolded.** It is still phrased through `FixedBound`, `QEqBound` (which contains `QMinimal`) and `QNear`. Its own docstring calls it a repackaging of `height_through` and of `rational_equation_to_graph` read through `fixed_iff`:
  ```lean
  theorem main_transfer (S : QUnits) (k : Nat) (hk : 3 ≤ k) :
      (∀ B : Nat, 0 < B → FixedBound S k B →
        ∀ j, 2 ≤ j → j ≤ k → QEqBound S j ((4^j * (4*B))^j)) ∧
      (∀ α : Nat, 0 < α → QEqBound S k α → FixedBound S k ((4*α)^edgeCount k))
  ```
  Only `all_lengths_conventional` is unfolded, and even it keeps `Supported`, `Nodes`, `Sparse` and `differences (arcs k)`.

**The descriptions themselves are correct.** I proved both missing equivalences in `scratch_C/build/ProbeAuditSupplement.lean`. It compiles with `-DwarningAsError=true`, and both theorems use only the three standard axioms:
```lean
theorem qunits_iff_admissible (U : Rat → Prop) :
    (∃ S : QUnits, S.ok = U) ↔
      ((∀ q, U q → q ≠ 0) ∧ (∀ q, U q → U (-q)) ∧ (∀ q, U q → U (2*q)) ∧ (∀ q, U q → U (q/2)))
theorem supported_iff_smooth {S : List Nat} (ps : Primes S) (q : Rat) :
    Supported S q ↔ q ≠ 0 ∧ Smooth S q.num.natAbs ∧ Smooth S q.den
```

**Suggested fix:**
- Add these lemmas to Audit.lean.
- Restate `main_transfer` with realizations, H(x/y) ≤ N and nondegeneracy unfolded, as was done for `all_lengths`.
- Otherwise, reword §1.4 and §10.2 to list exactly what is audited.

##### 3. Table 1 claims correspondences for Lemmas 3.5/3.6 and 5.3 that do not hold as stated

**Location:** Table 1, rows "Lemmas 3.5, 3.6" and "Lemma 5.3"; §10.4 does not list the gaps either.

**Lemmas 3.5 and 3.6.** A route in Lean is not a path. It is a recursively defined list of difference values, and the recursion is the conclusion of Lemma 3.5(i):
```lean
def Route : (xs : List Int) → (Mask xs → Int) → List Int → Prop
  | [], _, l => l = []
  | _ :: xs, f, l =>
    (∃ t, Route xs (layer f false) t ∧ l = sw f (top xs) :: t) ∨
    (∃ t, Route xs (layer f true) t ∧ l = sw f (empty xs) :: t)
theorem route_spec (xs : List Int) (f : Mask xs → Int) (l : List Int) (h : Route xs f l) :
    l.length = xs.length ∧ l.sum = f (top xs) - f (empty xs) ∧ l ⊆ pool xs f
theorem integrate (xs : List Int) (f : Mask xs → Int) (w : Int → Int) (z : Int)
    (h : ∀ l, Route xs f l → (l.map w).sum = z) :
    ∃ g : Mask xs → Int, g (empty xs) = 0 ∧ g (top xs) = z ∧
      ∀ i j, CornerStep xs i j → g j - g i = w (f j - f i)
```
Against the paper:
- **3.5(i)** is a definition here, not a theorem.
- **3.5(ii)** is proved only for the length d. "One edge in each coordinate" is not stated.
- **3.5(iii)** and "every vertex of G_k lies on a route cycle" are not formalized. Appendix A says the spanning property was only checked by computer for k ≤ 16.
- **3.6(i):** `integrate` proves it only for φ = w ∘ (edge difference of f), not for an arbitrary φ on E(C_d).
- **3.6(ii)** appears only inside the proof of `Converse.monochrome`, which is not cited.
- `route_balance` is a step in the proof of Theorem 1.2(b), not a counterpart of either lemma.

**Lemma 5.3.** The paper assumes only U = −U and a zero sum whose tail has distinct subset sums. The cited theorem is:
```lean
theorem placement {u : Int} {xs : List Int} (odd : u % 2 = 1)
    (hm : Minimal (u :: xs)) (hs : Sep xs) (d : Nat)
    (a b : List Int) (split : a ++ b = pad u xs d) :
    (∀ p q : Vertex a b, pos p = pos q → p = q) ∧
    pos (right a b) - pos (left a b) = u ∧
    ∀ p q : Vertex a b, Edge p q →
      pos q - pos p ∈ u :: (a ++ b) ∨ pos p - pos q ∈ u :: (a ++ b)
```
- **Oddness.** With d = 0 this gives the first sentence of Lemma 5.3, but only with the extra hypothesis `u % 2 = 1`. Lemma 5.3 has no valuation hypothesis, so the oddness convention of §10.2 does not explain it.
- **Edges of W_k.** `Edge` is built from `Step`, the edges of the full cubes, i.e. W_k. Remark 3.8 says "we do not use W_k". G_k is reached only through `sparse_edge`.
- **The last sentence of 5.3** ("every term is, up to sign, an edge difference") is `Recovery.read_all`, which Table 1 does not cite: `Minimal (u :: (a ++ b)) → ∀ v ∈ u :: (a ++ b), Readable a b v`. The sign-precise "Moreover" sentence (δ_e = y_t for t ≤ a and −y_t for t > a) is not formalized.
- **`sparse_recovery`** additionally needs `∀ x, U x → U (2*x)`, which Lemma 5.3 does not. It is a padded combination of Lemmas 5.2 and 5.3 used in the proof of Theorem 1.2(b). Its readability clause is `∃ w, Readable a b w ∧ (2^d*v = w ∨ 2^d*v = 2*w)`.

**Suggested fix:**
- Relabel the rows, e.g. "Lemma 5.3 for an odd head (`placement`, d = 0) and `read_all`; `sparse_recovery` is the padded variant used for Thm 1.2(b)".
- Cite `read_all`, `monochrome` and `pad_closed`.
- Add to §10.4 the parts that are not formalized: Lemma 3.5(ii) "one in each coordinate", 3.5(iii), route-cycle spanning, 3.6(i) for arbitrary φ, the signs in 5.3, and 5.3 without oddness.
- Alternatively, formalize them; each is short given the existing infrastructure.

##### 4. Appendix A cannot be followed from the repository, and the scripts do not enforce §10.1

**Location:** Appendix A (l. 1435–1464; PDF p. 18), §10.1 (l. 1227–1235), §10.4 (last paragraph).

**(a) Missing files.**
- Appendix A says the scripts and the manuscript are in `experiments/009` of the public repository.
- The clone provided has neither `experiments/009/paper/` nor `checks/`. This holds at HEAD `dc7cc26` on `main` and on all remote-tracking branches: `origin/main`, `origin/docs/experiment-readmes` and `origin/experiment/007-mathematical-domino`.
- So `cd ../paper && sh lean/verify_audit.sh` and the three `python3 -B checks/...` commands fail from a clean checkout.
- The computer checks cited in §10.4 and Appendix A therefore cannot be reproduced from the repository:
  - counts for k ≤ 24;
  - series-parallel structure, no K4 minor, 2-connectedness and route-cycle spanning for k ≤ 16;
  - rigidity for k ≤ 7;
  - no matching cut for k ≤ 6;
  - the arithmetic tests.
- `graph_checks.py` and `arith_checks.py` exist only in the authors' working directory `paper009/checks/`, outside both the review package and the repository.
- I could not check the live GitHub repository (no network).

**(b) No toolchain pin.**
- Experiment 009 has no `lean-toolchain` and no lakefile, although experiments 001–008 have them.
- The scripts run whatever `lean` comes first on `PATH`; they print `lean --version` but do not check it.
- elan has no default toolchain on this machine.
- With Lean 4.33.1 the build fails at `Bridge.lean:49` and on the `List.Sublist.cons₂` rename. A reader with a newer toolchain sees what looks like broken proofs.

**(c) No version pin in the paper.**
- The paper gives no commit hash or checksums. `SHA256SUMS` exists in the repository and matches.
- The risk is real. During this review an untracked `experiments/009/paper/lean/Audit.lean` appeared in the clone (21836 bytes, SHA-256 `407140c3…`). The review copy has 21203 bytes and SHA-256 `8a4ba1d0…`. The new file adds 20 `#print axioms` lines and is in no commit. I audited the frozen review copy.

**(d) The scripts do not certify the hygiene claims.**
- `verify_lean.sh` searches no files for forbidden tokens.
- `verify_audit.sh` searches only Audit.lean, and only for `sorry|admit` and `^axiom `. An `if grep … || grep …` construct also treats a grep error as a pass.
- `-DwarningAsError=true` rejects `sorry` but accepts a new `axiom` (exit 0, demonstrated above).
- A passing run therefore does not establish "no … new axioms", and "depend only on …" relies on someone reading the output.
- The scripts print no axioms at all for `route_spec`, `integrate`, `route_balance`, `fixed_iff`, `arcs_count` or `arcs_complete`. I printed them myself; all are within the three standard axioms.

**Suggested fix:**
- Commit `paper/` (with `lean/Audit.lean` and `lean/verify_audit.sh`) and `checks/`.
- Add `lean-toolchain` = `leanprover/lean4:v4.24.0` to `checkpoint-2026-12-11/` and `paper/lean/`, or add a lakefile.
- Make the scripts abort unless `lean --version` reports 4.24.0.
- Add one script that, from a clean checkout:
  - builds all 22 files;
  - searches all of them for forbidden tokens;
  - checks every `#print axioms` line against {propext, Classical.choice, Quot.sound};
  - covers every Table 1 declaration.
- Cite the commit hash and the SHA-256 of Audit.lean in Appendix A.

#### Minor issues

1. **§10.3, conditional nature of Cor 1.4.** The text is accurate. It should add two facts:
   - no instance of `GraphInput`/`EqInput` is established formally, so the formal corollary has never been applied;
   - Φ_j and Ψ are never run; only the single-row tests appear in `Smoke.lean`.

   I checked formally (`ProbeVacuity.lean`) that the hypotheses are real constraints:
   - for S = [2] and k = 3, the empty list satisfies neither: `¬ GraphInput (sUnits [2] _) (arcs 3) []` and `¬ EqInput (sUnits [2] _) 3 []`;
   - `termTest (unitTest [2]) 3 [1,1,-2] = true` and `graphTest (unitTest [2]) 3 [1,1,2] = true` hold by `decide +kernel` (plain `decide` gets stuck on irreducible `Rat` operations).

   Optionally add a formal toy instance for k = 3, S = {2}: up to order, every nondegenerate length-3 zero sum in ±2^ℤ is ±2^m·(1,1,−2), by a 2-adic argument.
2. **§10.3 ASCII block.** `in` is not Lean syntax for `∈`, so the block does not parse. Print the Unicode source verbatim instead. Apart from this, the block is token-identical to Main.lean (`scratch_C/logs/compare_translit.log`).
3. **§8 (l. 1052), edge order.** The paper says "Fix the order of the edges of G_k used in the formal development" but never states that order. The hypotheses of Corollary 1.4 and the output of Ψ depend on it. The order in `arcs k` is:
   - the closing edge ℓr first;
   - then `switches (A k)`, then `switches (B k)`;
   - within each list: the two switch edges (one if d = 1), then the edges of layer 0, then those of layer 1, recursively.
4. **Missing citations in Table 1:**
   - `vertexList_all`, `vertexList_nodup` (counts row);
   - `sparse_irrefl` (edge-list row);
   - `fixed_iff` (Cor 1.3 row);
   - `read_all` (Lemma 5.3);
   - `monochrome` (Lemma 3.6(ii));
   - `pad_closed` (Lemma 5.2, membership in U);
   - `switch_count`, `switches_ok` and `corner_read` (Lemma 3.2(i),(ii)). These are formalized but not listed.
5. **§10.4 is incomplete.** Besides the items in Major issue 3, it omits:
   - Prop 3.7(ii), "G_3 is a triangle, G_4 = K_{2,3}" (only "absence of triangles" is listed);
   - Lemma 2.1(i),(ii) and its consequences for rational heights (the Near lemmas exist only for integers);
   - the §2.3 statements that δ(f) determines f up to a constant and that normalizations agree exactly up to an affine map;
   - "U_S is admissible only if 2 ∈ S";
   - Cor 1.3(iii) as a statement;
   - Remark 8.1, which is a mathematical effectivity claim.

   Also, Example 6.3 is in §6, not in "the examples in §9".
6. **Remark 3.8** says W_k is not used, but `Edge`/`Step` in `placement` are W_k. Add a sentence.
7. **Integers.** Theorem 1.2 says "Let B ≥ 1" and "Let α ≥ 1", but ≍_N is defined only for integer N ≥ 1 (l. 159–160), and Lean has `B α : Nat`. Write "integer B ≥ 1", and likewise for α.
8. **Integer form.** §10.2 discloses the integer core, but Table 1 marks only the Lemma 5.2 row "(integer form)". Lemmas 5.3, 6.1 and 7.1 are integer form too.
9. **Generality.** State it where it matters:
   - `corner_lemma` holds for d ≥ 0;
   - `rigid` holds for every k;
   - `fixed_transfers` and the `QUnits` results need no primality.
10. **`autoImplicit`** is on in every file. Nothing depends on it, since everything compiles with it off, but switch it off for the published version.
11. **Scripts.** `verify_lean.sh` creates its build directory `./lean-check.*` inside the git checkout; use `$TMPDIR`, as `verify_audit.sh` does.
12. **Unused declarations; wording.**
    - `Bridge.collision` and the integer `Bridge.height_equivalence` are proved but never used or mentioned; mention or remove them.
    - §10.2's "a separate file transfers everything to the rationals" is in fact Rational.lean, Equivalence.lean and Fixed.lean.
    - Give the Lean commit hash (`797c613e…`) next to the version.

#### Specific checks requested

- **`QUnits` vs admissible sets.** Correct. `QUnits` has fields `ok`, `nz`, `neg` and `two : ok (2q) ↔ ok q`, which is equivalent to U ⊆ ℚ^×, −U = U, 2U = U. This is proved only in scratch (`qunits_iff_admissible`).
- **`Supported`/`sUnits` vs U_S.** Correct.
  - `Supported S` is the inductive closure of 1 under negation and under multiplication and division by each p ∈ S with p ≠ 0.
  - Under `Primes S` it equals U_S; proved only in scratch (`supported_iff_smooth`).
  - `sUnits S h` is this set packaged as a `QUnits`.
- **`QNear` vs H(x/y) ≤ N.** Correct for x, y ≠ 0 (`qnear_iff`).
- **`QMinimal` vs nondegeneracy.** Correct (`qminimal_iff`), including repeated entries.
- **Row and input predicates vs Corollary 1.4.** Correct.
  - `normalized xs row := ∃ y ∈ xs, row = xs.map (· / y)`.
  - `EqRow` and `EqInput` quantify over lists of length j (respectively k) in U with `QMinimal`.
  - `GraphRow` and `GraphInput` quantify over injective `f : Nodes k → ℚ` with differences in U along `Sparse`, taking `differences (arcs k) f`.
  - Unlike the paper, rows of L need not be nonzero. This is harmless: x/0 = 0 only enlarges λ.
- **`arcs k`/`Sparse` vs Definition 3.3.** Correct.
  - `CornerStep` is the recursive C_d: switch edges at the bottom and top of the layer, oriented 0→1, plus the layer edges.
  - `Vertex a b` is the wedge of two cubes at the origin, and `Sparse` adds the closing edge ℓ = (1^a,0^b) → r = (0^a,1^b).
  - An independent Python construction from the text equals `arcs k` as a set of oriented edges for k = 3..10. It has |V| = N(k) and |E| = M(k), no duplicates, and the K_{2,3} degree sequence for k = 4.
- **Palettes and λ(L).** These match §8 exactly.
  - `palette N` = {b/a : a, b ∈ [−N, N], a ≠ 0} = Pal(N).
  - `limit (ratios L)` = 1 + Σ(|num| + den) over all quotients within a row = λ(L).
  - `solveTerms unit j L` filters `words (palette ((4^j·(4λ))^j)) j`, so N_j = (4^{j+1}λ(L))^j.
  - `solveGraph unit k L` filters `words (palette ((4λ)^edgeCount k)) M`, so N_G = (4λ(L))^M.
- **Row tests.** `termTest` checks the length, that 1 occurs, that every entry is a unit, that the sum is 0, and that no nonempty sublist of the tail sums to 0. `graphTest` checks that 1 occurs, that every entry is a unit, that `differences (arcs k) (readGraph k l) = l`, and that the reconstruction is injective. Both match §8.
- **Rigidity vs Theorem 4.2.** Exact (row 9).
- **`main_transfer` and `all_lengths_conventional`.** They are Theorem 1.2 and Corollary 1.4. `main_transfer` keeps the auxiliary predicates (Major issue 2).
- **Can `GraphInput`/`EqInput` be satisfied?**
  - Mathematically yes, for every S ∋ 2 and every k. By Evertse and van der Poorten–Schlickewei there are finitely many normalized nondegenerate zero sums. Theorem 1.2(b) then bounds the heights of normalized realizations, and only finitely many rationals have bounded height.
  - Formally, no instance is established, although the hypotheses are not trivially true (the empty list fails both).
- **Is the unformalized finiteness theorem the only route?**
  - For general S and k, yes; the subspace theorem is ineffective.
  - Special cases have other routes, also unformalized:
    - S = {2}, k = 3: an elementary 2-adic argument;
    - S = {2} or {2, p}, k = 4, 5: Remark 8.1 points to Bajpai–Bennett and Vojta.
- **§10.3 transliteration.** Token-identical to the source (Minor issue 2).

#### What I checked

- **Builds:** copied the layout, verified byte identity and `SHA256SUMS`, and ran both scripts with timing. Rebuilt everything with `autoImplicit` off, and once with Lean 4.33.1.
- **Hygiene:** searched all 22 files for unsound or weakening constructs; checked the character set and namespaces.
- **Axioms:** `#print axioms` for 54 declarations, covering every Table 1 entry and the main intermediate lemmas.
- **Statements:** read every Lean file in full (2770 checkpoint lines plus 497 audit lines), including all definitions behind the main statements. Printed the elaborated types of all cited declarations.
- **Names:** resolution of every Table 1 identifier.
- **Graph:** independent recomputation of G_k, compared with `arcs k` for k = 3..10.
- **Transliteration:** mechanical token comparison of §10.3 with Main.lean.
- **Text:** PDF against tex for the abstract, §1.4, §10, Table 1 and Appendix A; theorem numbering.
- **Hypotheses of Corollary 1.4:** formal checks that they are not trivially true, plus supplementary audit lemmas for `QUnits` and `Supported`.
- **Safeguards:** tested what `warningAsError` catches.
- **Repository:** read-only git inspection (`log`, `ls-tree`, `branch -a`, `diff --stat HEAD`, `status`, all with `--no-optional-locks`) for `paper/`, `checks/` and toolchain files.

Artifacts are in `(private scratch directory of referee C, not published)` (`logs/`, `build/`, `scripts/`).

#### What I did not check

- **The live GitHub repository.** There was no network access; I saw only the local clone and its remote-tracking refs.
- **The Python checks.** `graph_checks.py` and `arith_checks.py` are not in the review package or the repository. Copies exist in the authors' working directory, but I did not run them, so the computer checks in §10.4 and Appendix A are unverified by me.
- **Independent kernel replay.** No `lean4checker` was available for 4.24.0, and nothing was downloaded. I relied on Lean's own kernel check during elaboration.
- **Other platforms.** I built only on macOS arm64.
- **Mathematics outside the formal scope:** the proofs in the text, the finiteness theorems, and the effectivity claims of Remark 8.1.
- **Every tactic step.** The proofs are kernel-checked; I audited statements and definitions.
- **The authors' newer working files** (`paper009/out/`, which includes a newer main.tex). This report concerns the frozen review copy only.


## Response to round 1


### Response to the round-1 reports (simulated internal review)

The referees received a review copy with these files:
- `main.tex` / `main.pdf`: the revised manuscript.
- `main_round1.tex`: the round-1 version, for comparison.
- `references.bib`, `figures/`.
- `lean/`: Audit.lean, verify_audit.sh, the new verify_arcs.sh and ArcsDump.lean, and lean-toolchain.
- `checks/`: graph_checks.py, arith_checks.py and the new compare_arcs.py.
- `verify_audit_run.log`, `graph_checks_run.log`: the runs of the revised scripts.

The Lean checkpoint files are unchanged, in `experiments/009/checkpoint-2026-12-11`.

#### Global changes

- **Notation.** The half-cube is now D_d; C_k means only the cycle. The constant in Lemma 6.1 is now κ_n = 4^{n+1}β, and the graph-side bound is β (formerly B). Arms are still A and B.
- **Terminology.** "Rigid" is now "rook-rigid" throughout. Remark 4.3 states that rook-rigid ⇔ S-prime holds for all graphs under KLP's definition, and introduces basic S-prime graphs.
- **Title.** The title is now "…of a single sparse graph". "Series-parallel" was removed from the abstract and the keywords. MSC 05C83 was dropped.
- **Abstract and §1.** The abstract now says that bounds determine each other: α ⇒ (4α)^M, and β ⇒ (4^{j+1}β)^j for 2 ≤ j ≤ k. Shorter lengths are attributed to dyadic splitting (Remark 5.3), not to G_k. Cycles are restricted to length ≥ 4. The S-prime characterization was added.

#### Referee A

- **M1 (overstated).**
  - The abstract and §1.5(1) now speak of bounds and lists that determine each other.
  - New Remark 5.3 ("shorter lengths"): a bound α for length k gives 2α for all lengths 2 ≤ j ≤ k without a graph. It is cited after Cor 1.3 ("(ii)⇔(iii) does not involve G_k") and in §1.
  - "Slightly" was deleted.
  - §1.2 says that M grows like 2^{k/2} (M(20) = 2301) and that the proof of (b) gives exponent M − 1.
  - §11.2 now says "as far as bounds are concerned".
- **M2 (Győry precursors, △-connectivity).**
  - Győry 1980 and 1982 and the 2008 survey are now cited in §1 and §11.1.
  - GHT2014 §5 (graphs held together by triangles) is discussed in §1.5 and §11.1 as the k = 3 mechanism. G_k is triangle-free for k ≥ 4.
- **M3 (rigidity half general, converse, GHT2016).**
  - New Proposition 7.4 (a): any connected rook-rigid G with cycles of length ≤ c and bounds α for nondegenerate zero sums of all lengths ≤ c gives α^{M−1}. (b) Any non-rook-rigid connected G has U_S-realizations with unbounded ratios when S contains all primes < N.
  - New Remark 7.5 states the qualitative equivalence: finitely many realizations for all S ⇔ rook-rigid. It is attributed as essentially known, implicit in the proof of GHT2016 Thm 5.1, with the relation to EG88 Thm 2′ spelled out. It is not claimed as new.
  - §1.5(2) was rewritten accordingly.
- **M4 (S = {2}, Bajpai–Bennett, Vojta, announcements).**
  - Remark 8.1 now proves the elementary bound (n−1)! for S = {2}. This gives α = (k−1)! and the explicit bound (4(k−1)!)^M; Cor 1.4(b) then determines the U_{2}-realizations.
  - Bajpai–Bennett is quoted as [Thm. 1]: number field, S a set of places containing all infinite places, |S| ≤ 3, five terms, nondegenerate (no vanishing two-term subsum).
  - Vojta is now mentioned only as "they attribute… to Vojta's thesis". We did not verify the thesis ourselves, so it is not cited directly.
  - The announcements sentence was deleted, and "would require" became "seem to require".
  - **Worked example: not done.** Instead, §8 now says that Φ_j and Ψ are finite but far from practical (Ψ runs through at least (4λ)^{M²} tuples). They prove equivalence of the list problems, not a method.
- **M5 (overloaded symbols).**
  - C, B and the exponents a, b in Appendix A (now s, t) were renamed.
  - Kept, as standard generic letters: N in ≍_N, Pal(N), N_j, N_G; L for the list next to the layers L_0, L_1; R; and v. Each is local to its section.
- **Minor issues.**
  - **1.** Kept: the abstract says the finiteness theorems are not used in these proofs.
  - **2–3.** Cycles of length ≥ 4. Prop 9.2(i) gives C_4 for every nonempty S, with the example from Ruzsa (p. 678), cited.
  - **4.** §2.2 now characterizes admissible sets as unions of cosets of ⟨−1,2⟩ and says U_S is admissible iff 2 ∈ S.
  - **5.** Group-scaling sentence fixed.
  - **6.** β and α are integers.
  - **7.** Exponent M − 1 noted.
  - **8.** "Connected" added.
  - **9.** Def 5.1 is written with y_i = u/2^i.
  - **10–12.** Lemma 6.1 Cases 1–2 and Example 6.3 fixed.
  - **13.** §8 now gives the edge order, the orientation, the palette, positions instead of subtuples, soundness for every L, and the reconstruction path for Ψ. It also says that the maximum would do in place of the sum in λ(L).
  - **14.** "Infinite ones".
  - **15.** G_3 bijection via the route-cycle tuple.
  - **16.** Prop 9.1(i): some 4-cycle carries (x_1,…,x_4) up to order.
  - **17.** §9.3 covers parity for all S with 2 ∉ S: graphs with U_S-realizations are bipartite, and odd k gives none (Ruzsa Thm 3.1). CHKT Thm 1.2 is cited for S = {p}. Q12.2 is restricted to even k.
  - **18.** Q12.3 for number fields, hedged.
  - **19.** The m+1 vs N(k) comparison was deleted.
  - **20.** Schlickewei 1977 and Yu 2007 (Forum Math. 19, 187–280) were added.
  - **21.** "Evertse and, independently, van der Poorten and Schlickewei".
  - **22–23.** Done.
- **Typos.** All done.

#### Referee B

- **M1 (basic S-prime, Brešar, Lamprey–Barnes 1995).**
  - New Proposition 4.7 proves that every proper subgraph H with an edge has |E(H)| < 3/2(|V(H)| − 1). So G_k is basic S-prime. This is your φ-argument, written out (Steps 1–4) and checked by us. It was also checked by computer: every edge subset for k ≤ 7.
  - Lamprey–Barnes 1995 was added.
  - §1.5 and §11.3 now say that G_3 and G_4 are the only basic S-prime graphs on ≤ 6 vertices [KLP §3], and that G_5 ≅ A_4.
  - **Brešar 2004 remains open.** We could not consult the full text, and the paper says so explicitly (§1.5, §11.3, after Prop 4.7).
- **M2 (K_2).** Cor 4.4 is replaced:
  - New Lemma 4.4: a rook-rigid graph with ≥ 3 vertices has no matching cut. Connectivity is not assumed, and the constancy step is spelled out.
  - Cor 4.5 applies it to G_k.
  - The KLP Cor. 2 paraphrase now says "stated for connected graphs", with K_2 as the reason for the ≥ 3 vertices.
  - Remark 4.6 says that the BFP bound applies to rook-rigid graphs on ≥ 3 vertices. The bound goes back to Farley–Proskurowski, and BFP characterized the extremal graphs. The bowtie shows that extremal graphs need not be S-prime.
- **M3–M4.** Fixed: D_d, rook-rigid.
- **M5 (framing).** Title, abstract and Thm 1.1 changed. Thm 1.1 now defines two-terminal SP with terminals o, ℓ, and says G_k is basic S-prime with no matching cut.
- **m1.** Your shorter proof of Lemma 4.1(b) is used.
- **m2.** Lemma 3.5(ii) is proved directly.
- **m3.** Prop 3.7(ii): the parity colouring is explicit; G_k is bipartite iff k is even.
- **m4.** The decomposition follows from Def 3.1. Duffin is credited with the K_4-subdivision characterization; we use only the easy direction.
- **m5–m6.** Remark 4.3 and Remark 4.6 give the KLP definitions, A_n with explicit edges, A_3 ≅ G_4, the explicit isomorphism A_4 ≅ G_5, and the max-degree argument for k ≥ 6.
- **m7.** Done (see M2).
- **m8.**
  - Prop 9.2(i): C_4 for every nonempty S.
  - "Ratios of edge differences of unbounded height."
  - Splittings exist exactly for degenerate realizations.
  - Your explicit U_{2}-realization of G_4 is used: route cycles (1,2,−1,−2), degenerate, and (4,−1,−1,−2), nondegenerate.
- **m9.**
  - Fig. 2 caption mentions the first coordinate.
  - Fig. 3: the caption explains the blue edges. G_6 is redrawn with the cube projection of Fig. 2, including dotted missing edges, and a shaded route cycle of length 6.
  - Fig. 4: vertices are labelled "f-value ↦ image".
- **m10.**
  - Brešar is worded as above.
  - Klavžar–Peterin: "characterized the subgraphs, induced subgraphs and isometric subgraphs of Hamming graphs".
  - Your remark (iii) on D_d plus 0^d1^d was not added.
- **m11.** The one-arm design sentence was added in §1.1.
- **m12.** See M2.
- **Typos.**
  - Done: "realize"; "the two cases cannot both occur"; ≅; Def 3.4 wording; "two-terminal series-parallel"; Duffin; BFP wording; Fig. 3 caption; abstract "placement".
  - Not changed: π = (x,y) is kept, because Lemma 4.1 introduces it explicitly.
- **New in the paper (not requested).** Prop 3.7(iv): every cycle of G_k has at most k edges, which Prop 7.4 needs. It is proved via the fact that all bottom–top paths in D_d have exactly d edges. It was checked by computer for k ≤ 9.

#### Referee C

- **M1 (names).** Table 1 now uses the convention `name (File)` = `Bridge.name` in `File.lean`, stated in §10.1 and in the caption.
- **M2 (audit lemmas).**
  - Audit.lean now contains `qunits_iff_admissible`, `supported_iff_smooth`, `sUnits_ok`, `main_transfer_conventional` (Thm 1.2 with all predicates unfolded), `vertexList_all`, `vertexList_nodup` and `sparse_irrefl`.
  - `Sparse` versus Defs 3.1/3.3 is checked by inspection and by the new `verify_arcs.sh`. That script prints `arcs k` for k = 3..10 and compares it, with order and orientation, with an independent Python implementation. A negative test was run (a modified list is rejected).
- **M3 (overstated rows).** Table 1 rows now say:
  - Lemma 3.5: (i) is the definition; (ii) only the number of edges; (iii) is not formalized.
  - Lemma 3.6: (i) only for φ = w∘δf; (ii) inside `monochrome`.
  - Lemma 5.4: integer form with odd head; W_k edges, restricted via `sparse_edge` (Remark 3.8 says so); `read_all` gives terms up to sign; `sparse_recovery` is the padded combination used for (a).
  - "Integer form" is marked on all relevant rows.
- **M4 (reproducibility).**
  - Appendix A gives the `ELAN_TOOLCHAIN` commands, `lean/lean-toolchain`, the checkpoint commit dc7cc260 and the SHA256SUMS.
  - `verify_audit.sh` works in `$TMPDIR` and enforces hygiene and axioms (68 reports, 54 declarations, all Table 1 entries covered). It also turns `autoImplicit` off.
  - The checkpoint's own `verify_lean.sh` is unchanged (historical file) and is described as building inside the checkout.
- **Minor issues.**
  - **1.** §10.3 says that no instance of GraphInput/EqInput is constructed formally, that Φ_j and Ψ were never run, and that the hypotheses are not vacuous (the empty list fails for S = {2}, k = 3).
  - **2.** The statement is printed with the Unicode symbols of the source (alltt).
  - **3.** The edge order is given in §8.
  - **4.** The missing citations were added to Table 1.
  - **5.** §10.4 now lists:
    - Prop 3.7(ii)–(iv) and Lemma 3.5(iii);
    - Lemma 2.1(i),(ii) for rationals;
    - the §2 facts;
    - "U_S admissible only if 2 ∈ S";
    - Cor 1.3(iii) as a statement (in Table 1);
    - Remark 8.1;
    - Example 6.3;
    - the new results (Lemma 4.4, Prop 4.7, Remark 5.3, Prop 7.4, Remark 7.5).
  - **6.** Remark 3.8 was fixed.
  - **7.** Integer β, α.
  - **8.** Done.
  - **9.** Generality is stated in Table 1.
  - **10.** `autoImplicit`: the checkpoint files are historical and unchanged. `verify_audit.sh` compiles everything with `-DautoImplicit=false -DrelaxedAutoImplicit=false`.
  - **11.** See M4.
  - **12.** The unused `collision` and `height_equivalence` are mentioned after Table 1. Rational/Equivalence/Fixed are named, and the Lean commit 797c613e is given.


## Round 2


### Referee report A, round 2

**Manuscript.** "Rational S-unit equations via realizations of a single sparse graph", revised draft (26 pages), read together with the authors' response to the round-1 reports.

**Scope.** My round-1 sections (Sections 1, 2, 5–8, §9.1, §9.3, §11.1, §11.2, §11.4, Section 12) and the new material in them: Remark 5.3, Proposition 7.4, Remark 7.5, Remark 8.1, the revised §9.3, Sections 11–12, the abstract and the introduction. I also checked Proposition 3.7(iv), which Proposition 7.4 uses.

**Conventions.** Page numbers refer to the revised PDF and citation numbers to its bibliography: [2] Bajpai–Bennett, [8] Ćustić–Hajdu–Kreso–Tijdeman, [15] Evertse–Győry 1988, [17] and [18] Győry–Hajdu–Tijdeman I and II, [30] Ruzsa. As instructed, I accessed no literature in this round. What I say below about [17] and [15] rests on round 1: the arXiv version of [17] (1408.5873) and the zbMATH review of [15].

#### 1. Summary and recommendation

The revision deals with all five major points of my round-1 report.

- The abstract and introduction now claim only what is proved: bounds and lists determine each other, shorter lengths come from dyadic splitting rather than from G_k (Remark 5.3), and the size of M is stated.
- Győry is credited with introducing the graphs, and [17, §5] is discussed as the triangle (k = 3) mechanism.
- The rigidity half is proved for every rook-rigid graph, with a converse (Proposition 7.4) and a hedged qualitative attribution (Remark 7.5).
- Remark 8.1 gives a fully explicit case: S = {2}, every k.

All new mathematics in my remit is correct, and I found no error. What remains is bibliographic precision where the paper positions itself against Győry–Hajdu–Tijdeman and Evertse–Győry, plus a few wording points.

**Recommendation: minor revision.**

**What blocks submission:** only A1 below. The attributions to [17] and [18] in §1.5, Remark 7.5 and §11.1 must be checked against the published papers and made consistent. The other items are quick fixes or optional.

**Significance.** It remains modest. The main theorem is a structural reformulation with no new Diophantine consequence. Its Diophantine content is direction (a), whose hypothesis (a bound for realizations of G_k) cannot at present be obtained except through zero sums. The paper now says plainly that it gives no new finiteness theorem or bound (§1.5, §11.4), so I would not block on this. Whether that suffices for a specialist Diophantine journal is for the editor to judge.

#### 2. Status of the round-1 points

##### Major points

**M1, overstatement: resolved.**
- The abstract and §1.5(1) now speak of bounds and lists that determine each other.
- Remark 5.3 proves the graph-free reduction of shorter lengths to length k, and the text after Corollary 1.3 says that (ii)⇔(iii) does not involve G_k.
- "Slightly" is gone. §1.2 gives M(20) = 2301 and the exponent M − 1.
- §11.2 adds "as far as bounds are concerned".
- One residual phrase remains (B4).

**M2, Győry and [17, §5]: largely resolved.**
- Győry 1980, 1982 and 2008 are credited in §1 and §11.1.
- [17, §5] is presented as the k = 3 mechanism, with the triangle-freeness of G_k for k ≥ 4 (§1.5, §11.1).
- Not resolved: my request to check which of [17] and [18] contains which result (A1).

**M3, rigidity half: resolved.**
- Proposition 7.4(a) is the general principle with constant α^{M−1}, and 7.4(b) is the converse.
- Remark 7.5 gives the qualitative equivalence, and §1.5(2) no longer presents the principle as new. Residual phrasing: B5.
- For the attribution, see A1, B9 and C3.

**M4, application and effectivity: resolved, apart from the worked example, which was declined.**
- S = {2}: Remark 8.1 gives α = (k−1)! and an explicit bound for every k. It is correct and can be sharpened (B3).
- Bajpai–Bennett is now quoted with theorem number and hypotheses (see B10).
- Vojta is reported only as [2]'s attribution, which is acceptable.
- The sentence on announcements is deleted, and "would require" became "seem to require".
- Worked example, declined: the authors' reason (Φ_j and Ψ are impractical) answers a slightly different request, since I asked for an illustration, not a run of Ψ. Remark 8.1 now supplies the explicit consequence I asked for, so the decline is acceptable. C2 suggests a two-line illustration.

**M5, notation: partially resolved; the rest is acceptable.**
- The serious clashes are gone: C used for three objects, B for both arm and bound, C_n, and the appendix exponents.
- Keeping N, L, R and v as local generic letters is acceptable.
- One clash a reader meets early: ≍_N is introduced in §1.2 immediately after N = N(k) in Theorem 1.1, and N is also the vertex count in Proposition 7.4. Another letter for the height parameter would cost nothing.
- A new small overload: "admissible" in Remark 8.1 (B3).

##### Minor points and typos

All resolved, with the caveats noted.

| # | Status | Note |
|---|---|---|
| 1 | resolved | "not used in these proofs" is now accurate: the transfer, rigidity and list proofs use no finiteness theorem |
| 2 | resolved | cycles of length at least 4 |
| 3 | resolved | §1 and Prop. 9.2(i): every nonempty S |
| 4 | resolved | §2.2 |
| 5 | resolved | §1.2, "When U is a group" |
| 6 | resolved | Thm 1.2: β, α integers |
| 7 | resolved | text after Thm 1.2 |
| 8 | resolved | §2.3 |
| 9 | resolved | Def. 5.1 |
| 10 | resolved | Lemma 6.1, Case 2 |
| 11 | resolved | Lemma 6.1, Case 1 |
| 12 | resolved | Example 6.3, with P = {2}, Q = {3}; re-checked |
| 13 | resolved | §8 now has edge order, orientation, palette, positions, soundness for every L and the reconstruction path. I checked the path: each step is the bottom switch edge of a sub-layer, hence an edge of D_a. Keeping the sum in λ(L), with the remark that the maximum would do, is fine |
| 14 | resolved | |
| 15 | resolved | §9.1 |
| 16 | resolved | Prop. 9.1(i) |
| 17 | resolved | §9.3 and Q12.2; citation details in B6 |
| 18 | resolved | hedged; but now merged with another question (B8) |
| 19 | resolved | the comparison is deleted, and §11.2 is now accurate |
| 20 | resolved | Schlickewei 1977, Yu 2007 |
| 21 | resolved | "and, independently" |
| 22 | resolved | title, abstract, MSC |
| 23 | resolved | §1.2 |
| typos | resolved | abstract range, orientation reference, "realize", edge order, "infinite place", announcements |

#### 3. The new mathematics

##### Remark 5.3 (shorter lengths): correct

1. Put a term u of minimal 2-adic valuation first. By Lemma 5.2(a), split_{k−j} is then a nondegenerate zero sum of length k.
2. Its terms include every x_i with i ≠ i_0, together with u/2 if j < k, or u itself if j = k.
3. Pairs not involving i_0 are therefore ≍_α. Since x ≍_2 x/2, also x_i ≍_{2α} u.

Only the admissibility of U is used.

##### Proposition 3.7(iv): correct

**Paths in D_d.**
- A bottom–top path in D_d crosses between the layers an odd number of times, so it uses exactly one switch edge.
- That switch edge must be the first or the last edge of the path, because a path cannot revisit s or t.
- Induction then gives exactly d edges.

**Cycles of D_d.** A cycle meeting both layers is the union of two bottom–top paths, so it has 2d edges. Any other cycle lies in one layer.

**Cycles of G_k.**
- A cycle avoiding the closing edge lies in one arm, since o is a cut vertex of the union of the arms. It therefore has at most 2a ≤ k edges.
- A cycle through the closing edge has a + 1 + b = k edges.

This gives the value c = k used after Proposition 7.4, and it agrees with my round-1 computation of the circumference for k ≤ 8.

##### Proposition 7.4: correct

**(a)**
1. First step: an α-closed set of positions of a zero sum of length ≤ c has zero sum. Proof by splitting off vanishing subsums. It needs only U = −U and is right.
2. Along a cycle, the colouring by R is α-closed, because H(−x) = H(x).
3. Vanishing along every cycle, in particular along the fundamental cycles of a spanning tree, makes φ a coboundary.
4. (g, f−g) is injective, because the two coordinates add up to f.
5. Rook-rigidity leaves only R = ∅ or R = E(G), because δ_e ≠ 0.
6. A chain through the connected graph on the M edges gives α^{M−1}.

For G_k, with c = k and Remark 5.3, this recovers (2α)^{M−1}, as the text says.

**(b)**
- Connectivity and non-collinearity give both a horizontal and a vertical edge.
- f_m = π_1 + 2^m π_2 is injective, because |δπ_1| ≤ N−1 < 2^m.
- Horizontal differences are nonzero integers of absolute value less than N. Vertical differences are 2^m times such integers. So all lie in U_S when S contains every prime below N.
- A vertical/horizontal quotient has absolute value, hence height, at least 2^m/(N−1).

Two small gaps in the wording: see B1.

##### Remark 7.5: the mathematics is correct; the attribution is suitably hedged but cannot be checked as written

**Mathematics.** Both directions of the qualitative statement are proved in the paper itself:
- "if" follows from Proposition 7.4(a) and the finiteness theorem. This holds for every S, including 2 ∉ S, since (a) needs only U = −U;
- "only if" is Proposition 7.4(b).

So no result in the paper depends on the attributions.

**Attribution.** The tone is right ("essentially known", "implicit in the proof", "closely related"), and the remark does not claim the statement as new. In that sense it does not overclaim. But as written neither a reader nor I can check it.

1. **[18, Thm 5.1]: see A1.**
2. **The step about cycle sums follows from the statement, not the proof.** The remark says the proof of [18, Thm 5.1] shows that the differences on E sum to zero along every cycle. This follows from the statement as quoted:
   - if multiplying the differences on E by ε_0 ≠ 1 gives another representation, subtract the two cycle relations;
   - this gives (ε_0 − 1) times the E-part of the cycle sum equal to 0, on every cycle.

   So the only claim about the proof itself is that it also covers representations with additional edges. Please say where in the proof this happens, or that inducedness is not used.
3. **Evertse–Győry 1988.** The computation is right. Take a non-collinear rook embedding with values in Q and π(o) = (0,0) (B9). It spans the subspace X_p = sπ_1(p) + tπ_2(p).
   - The subspace is two-dimensional. Neither coordinate is zero, by non-collinearity. And π_2 = λπ_1 would make every edge fix both coordinates, contradicting injectivity.
   - Every X_q − X_p with p ≠ q is nonzero on it, by injectivity.
   - Each edge form restricts to a multiple of s or of t.

   Under the definitions in the zbMATH review of [15], this subspace is admissible and degenerate, so the criterion is violated. There, "L₀-nondegenerate" means it carries restricted forms that are linearly dependent but pairwise independent. I cannot confirm the labels "Theorem 2′" and "(2′.1)". Please state the condition in words, so that it can be checked without [15].
4. **Optional strengthening:** see C3.

##### Remark 8.1: correct, and it can be sharpened

**The proof.**
- s_m ≠ 0 by nondegeneracy.
- v(s_m) ≥ e_{m+1}, because s_m is minus the sum of the later terms.
- Since s_m ∈ 2^{e_1}Z, this gives |s_m| ≥ 2^{e_{m+1}}. Also |s_m| ≤ m·2^{e_m}.
- Telescoping gives 2^{e_n − e_1} ≤ (n−1)!.

**Consequences.** α = (k−1)! and the bound (4(k−1)!)^M follow, and Corollary 1.4(b) applies.

**Improvement.** The bound is not sharp, and the same argument gives the sharp value 2^{n−2} (B3).

##### §9.2 example for G_4: correct

The map (o, a_1, a_2, ℓ, r) ↦ (0, 1, 4, 3, 2) is injective. Its differences are:
- 1, 2, 4, −1 on arm A;
- 2 on arm B;
- −1 on the closing edge.

All lie in U_{2}. The route cycles carry (1, 2, −1, −2), which is degenerate, and (4, −1, −1, −2), which is nondegenerate.

##### §9.3: the mathematics is correct; two citations unverified

**Parity argument.**
- Clearing denominators with primes of S makes all terms odd integers, so zero sums have even length.
- Hence every cycle of a U_S-realization is even, and the difference graph is bipartite.
- G_k has no U_S-realization for odd k, because its route cycles have the odd length k (Prop. 3.7(ii)).

**Citations.** I could not verify [30, Thm 3.1] or [8, Thm 1.2] in this round. As a check, I searched for zero sums with S = {3}, {5}, {7}, using exponents up to 3 and lengths up to 10 (9 for p = 7). Nondegenerate zero sums occurred exactly for the lengths n ≡ 2 (mod p−1), consistent with the cited statement. The statement needs n ≥ 3 (B6).

##### Sections 11 and 12

- **§11.1** is much improved. The remaining problem is the [17]/[18] attribution (A1).
- **§11.2** is correct. The cycle substitution checks: X_i = Y_i − Y_{i−1} and X_1 + ⋯ + X_m = Y_m. The misleading comparison is gone. The new last sentence refers to Remark 7.5; see B9 and C3.
- **§11.4** is accurate, apart from B7.
- **§12.**
  - Q12.2 is now restricted to even k, as it should be.
  - Q12.3 merges two questions (B8).
  - Q12.1 could record a necessary condition (C1).
  - Q12.4 is fine.

##### Abstract and introduction

Nothing of substance is overstated any more.
- The abstract matches Theorems 1.1 and 1.2 and Corollary 1.4.
- "Whose qualitative form is essentially known" is appropriately modest.
- §1.5 opens by saying the paper gives no new finiteness theorem or bound.

Two residual phrases are listed as B4 and B5.

#### 4. New issues

##### Needed before submission

**A1. Attributions to [17] and [18].** Locations: §1.5(2) on p. 5, Remark 7.5 on p. 17, §11.1 on p. 23.

What is wrong:
- **§11.1 gives two different sources for overlapping results.** It attributes "effective finiteness results under connectivity conditions on auxiliary graphs" to [18]. A few lines later it cites [17, §5] for the finiteness results on graphs held together by triangles. In the arXiv version of [17], §5 contains exactly such results: connectivity of G and of the triangle graph G^△, or of the graph ℋ(G) on △-components, including versions with explicit bounds on the number of exceptional classes (Thms 5.3 and 5.4 there).
- **The number "Thm 5.1" is ambiguous.** The paper's key attribution is to [18, Thm 5.1], described as a theorem on "doubly connected" graphs with a twist criterion. In the arXiv version of [17], Thm 5.1 is the △-connectivity theorem. zbMATH links both [17] and [18] to the same arXiv identifier, which may be the source of confusion.
- **I could not access [18] in either round.**

Fix:
- Check both published papers. Cite [17, §5] with theorem numbers for the auxiliary-graph results, unless [18] really contains further results of that kind.
- Confirm that [18, Thm 5.1] says what Remark 7.5 states, including:
  - the terminology "doubly connected";
  - the equivalence under which "infinitely many" is counted;
  - where its proof covers non-induced representations.
- State whether you have read [18] and [15], as you do for Vojta's thesis. If not, reduce the claims to what you have verified.

##### Minor

**B1, Proposition 7.4(b), pp. 16–17.**
- "These are S-units, since N ≥ 3": add why N ≥ 3. A connected graph on two vertices is K_2, which is rook-rigid.
- "Replace each value by its rank": X and Y are arbitrary sets, so write "relabel the values injectively by {0,…,N−1}".
- The condition 2^m ≥ 2N could be 2^m ≥ N; this is harmless.

**B2, sentence before Proposition 7.4, p. 16.** The proof of Theorem 1.2(b) does not use the claimed property that "the zero sums along its cycles have length at most k". It uses:
- the route cycles, of length exactly k, together with Lemma 3.6(ii);
- rook-rigidity;
- splitting, which is a property of U, not of G_k.

The sentence after Proposition 7.4 says this correctly. Reword the earlier one to match.

**B3, Remark 8.1, p. 18.**
- **Sharper bound.** Use |s_m| ≤ Σ_{i≤m}|x_i| in place of m·2^{e_m}.
  - With T_m = Σ_{i≤m} 2^{e_i − e_1}, the same two inequalities give 2^{e_{m+1} − e_1} ≤ T_m.
  - Hence T_{m+1} ≤ 2T_m and T_m ≤ 2^{m−1}, so 2^{e_n − e_1} ≤ T_{n−1} ≤ 2^{n−2}.
  - Equality holds for (1, 1, 2, …, 2^{n−3}, −2^{n−2}).
  - An exhaustive search for n ≤ 8, with exponent spread up to n allowed, confirms that 2^{n−2} is the maximum.
  - This gives α = 2^{k−2} and the bound (2^k)^M, or (2^{k−1})^{M−1} by Remark 7.2.
- **Wording.** "Is admissible in Theorem 1.2(b)" overloads "admissible"; write "can be taken as".
- **The list L.** Say which list L feeds Corollary 1.4(b): all normalized tuples (±2^{e_i}) of length k with spread at most log_2 α that pass the tests.

**B4, §1.5(1), p. 5.** "for every admissible set" also attaches to complete lists, but Corollary 1.4 is stated only for U_S with 2 ∈ S. Write "(bounds for every admissible set; lists for U_S with 2 ∈ S)".

**B5, §1.5(2), p. 5.** "The observation that rook-rigidity is the graph property that makes direction (b) work" is listed under "What is new", while Remark 7.5 calls the qualitative form essentially known. Suggest: "An explicit, quantitative form of the principle that rook-rigidity makes direction (b) work (Proposition 7.4), whose qualitative form is essentially known (Remark 7.5)". Keep the proof that G_k is rook-rigid and basic S-prime.

**B6, §9.3, p. 20.**
- The CHKT statement needs n ≥ 3: n = 2 satisfies n ≡ 2 (mod p−1) but is not a cycle length.
- [30, Thm 3.1] is cited for bipartiteness of the graph on Q. The zbMATH review of [30], which I read in round 1, describes a graph on Z. §11.1 says Ruzsa treats both graphs, so please make sure Thm 3.1 is the statement for Q, or say "the same parity argument".

**B7, §11.4, p. 24.** "For k = 4 and k = 5 and S = {2, p} they come from [2]": for k = 4 the cited result is Vojta's, as reported in [2]. Say so, as Remark 8.1 does.

**B8, Q12.3, p. 24.** It contains two unrelated questions: induced realizations, and number fields. Split it into two questions.

**B9, Remark 7.5, p. 17.**
- A rook embedding takes values in arbitrary sets X × Y. To speak of the subspace it spans, first relabel the values in Q, as in the proof of Proposition 7.4(b), and translate so that π(o) = (0, 0).
- Also give the conditions of [15] in words (see §3 above).

**B10, Bajpai–Bennett ([2]), §1 and Remark 8.1.**
- The quote now follows the zbMATH reading: places, with the infinite ones included. The publisher and arXiv abstracts speak of a set of primes with at most three elements. I could not re-check Theorem 1 in this round.
- If Theorem 1 counts only finite places, Remark 8.1 and §11.4 undersell it: S = {2, p, q} would also be covered.
- The claim as used is safe either way, but the description of S should match Theorem 1.

##### Optional

**C1, Q12.1.** By Proposition 7.4(b), with S the set of primes below |V(G)| (so 2 ∈ S), any graph with the required property must be rook-rigid. By Lemma 4.4 and Remark 4.6 it then has at least 3(|V(G)| − 1)/2 edges. One sentence would record this.

**C2, a two-line illustration for k = 4 and S = {2}.**
- Via Proposition 9.1 the U_{2}-realizations of K_{2,3} are easy to list.
- A quick search found largest ratio height 4, with normalized edge differences ±2^e for |e| ≤ 8.
- The bound from Remark 7.2 is (2α)^{M−1} = 8^5, with α = 2^{k−2} = 4.
- This would show the size of the loss concretely.

**C3, Remark 7.5: the converse direction.** The converse also seems to hold, under either reading of L₀-nondegeneracy that I know.
- Let V be an admissible, degenerate subspace of dimension ≥ 2.
- Write the restricted forms X_u|_V in coordinates adapted to the proportionality classes of the restricted edge forms. Take a class that lies in no dependent, pairwise independent set, and split off the span of the other classes.
- This gives an injective map V(G) → Q × W in which every edge changes exactly one coordinate. It is non-collinear, because both kinds of edges occur.

So for graph forms, with all X_u − X_v as additional forms, the criterion of [15] seems equivalent to rook-rigidity. If you check this against the exact definitions in [15], the "essentially known" in Remark 7.5 would rest on a published theorem statement rather than on the inner workings of a proof.

**C4, abstract.** "Basic S-prime" appears just after "S-units". Adding "(S for subgraph)" would avoid a moment's confusion.

**C5, §11.4.** For S = {2}, Proposition 7.4(a) with the elementary bounds for all lengths up to k already bounds the realizations, without anything specific to G_k. The G_k-specific content is direction (a). Saying so would sharpen the positioning.

#### 5. What I checked and what I did not

**Checked line by line in this round.**
- Remark 5.3; Proposition 3.7(iv); Proposition 7.4(a) and (b); the logic of Remark 7.5; Remark 8.1; the G_4 example in §9.2; §9.3.
- Revised Lemma 6.1 (both cases), Example 6.3, Lemma 7.1, the proof of Theorem 1.2(b), and Remarks 6.2, 7.2 and 7.3.
- §8: the edge order, palettes, the reconstruction paths, completeness and soundness, and the (4λ)^{M²} count.
- Propositions 9.1 and 9.2, and §§2.2–2.3.
- The abstract, §1, §11 and §12, against the theorems.

**Side checks outside my remit.**
- The proof of Lemma 4.4.
- The vertex and edge counts of A_n.
- The isomorphism A_4 ≅ G_5.
- deg o = k − 1.

**Computations.** Small exhaustive searches:
- the maximal spread for S = {2}, n ≤ 8;
- the lengths of nondegenerate zero sums for S = {3}, {5}, {7};
- the U_{2}-realizations of K_{2,3}.

**Not checked.**
- **Literature: none accessed in this round.** The following bibliographic statements are therefore unverified by me:
  - [18, Thm 5.1] and its proof;
  - [15, Thm 2′, (2′.1), §4];
  - [2, Thm 1];
  - [30, Thm 3.1, p. 678, pp. 679–680];
  - [8, Thm 1.2];
  - KLP [26, Cor. 2, Cor. 5, Thm 6, §3];
  - Lamprey–Barnes 1995;
  - Brešar.
- **Other referees' remits.** Proposition 4.7 and the rest of Sections 3–4 (Referee B); Section 10, Appendix A, the Lean files, scripts and logs (Referee C); the figures.


### Referee report B, round 2

**Scope.** I am Referee B, covering structural graph theory: Cartesian products, S-prime graphs, series-parallel graphs and tree-width.

I read:
- the revised manuscript, with the round-1 version for comparison;
- the authors' response: "Global changes" and "Referee B" in full, the rest for context;
- the graph-check script and its run log.

I re-ran the script and wrote independent checks (Section 6). I did no new literature lookups in this round. Statements about the literature rest on what I verified in round 1, and anything I could not verify is marked. This is a simulated internal referee report, not an external peer review.

#### 1. Summary and recommendation

- The revision takes up almost all of my round-1 points, mostly in the form I suggested.
- **All new graph theory is correct.** I checked line by line, and found no mathematical error, in:
  - Proposition 3.7(ii) and (iv);
  - the new proof of Lemma 4.1(b);
  - Lemma 4.4 and Corollary 4.5;
  - Remarks 4.3 and 4.6;
  - Proposition 4.7, Steps 1–4;
  - Proposition 9.2, the G_4 example and the parity paragraph of §9.3;
  - §1.5, §11.3 and Figures 2–4.
- **The computer evidence agrees with every statement I could test.** This includes an exhaustive confirmation, independent of the BFP bound, that K_3 and K_{2,3} are the only basic S-prime graphs on at most six vertices.
- **One round-1 item is still open:** Brešar 2004 has not been read (M1). I think this should be settled before submission (Section 5).
- **The new issues (Section 4) are small:**
  - a PDF bookmark that still says C_d;
  - an uncited attribution to Farley and Proskurowski;
  - two wordings, about KLP and about the bowtie;
  - a description of the computer checks that is broader than what the script does;
  - some nits in Proposition 4.7.

**Recommendation from the graph-theory side: minor revision.** In round 1 I recommended major revision.

Nothing in the mathematics blocks submission. Before submission I would settle Brešar 2004 and make the one-line fixes N1–N5.

#### 2. Status of the round-1 points

| Point | Status | Justification |
|---|---|---|
| M1 (basic S-prime, literature) | Partially resolved | Prop 4.7 now proves that G_k is basic S-prime, and the proof is correct (3.7). Lamprey–Barnes 1995 and the KLP small cases are cited. But Brešar 2004 is still unread. The "we have not checked" sentence I asked to remove has become "we have not been able to consult", now in three places (Section 5, N8). |
| M2 (K_2) | Resolved | Lemma 4.4 assumes at least 3 vertices and no connectivity. Remark 4.6 restricts the bound accordingly. One wording point remains (N3). |
| M3 (C_d vs C_k) | Resolved | D_d is used throughout the text and figures, and C_k means only the cycle. Leftover: the PDF bookmark (N1). |
| M4 ("rigid") | Resolved | "Rook-rigid" throughout. Only internal labels and one Lean identifier still contain "rigid". |
| M5 (framing) | Resolved | New title, running head, abstract, keywords and MSC. Thm 1.1 says "two-terminal series-parallel with terminals o and ℓ", and the two-terminal structure is now used in Prop 4.7. §1.5(2) is backed by Prop 7.4(a),(b). |
| m1 | Resolved | The shorter proof of Lemma 4.1(b) is adopted; I re-checked it. |
| m2 | Resolved | Lemma 3.5(ii) is proved directly, and "routes are paths" is stated. |
| m3 | Resolved | The parity colouring is explicit, and "bipartite iff k even" is proved. |
| m4 | Resolved | The decomposition now follows from Def 3.1, and Duffin is credited correctly. The easy direction via tree-decompositions is correct. |
| m5 | Resolved (caveat N7) | KLP's definition is paraphrased, and under it the equivalence holds for all graphs. The paraphrase should be compared with KLP's text. |
| m6 | Resolved | A_n is now called basic, with explicit vertex and edge lists. The paper adds an explicit isomorphism A_4 ≅ G_5, the KLP location for G_3 and G_4, and the max-degree argument. I checked all of it. |
| m7 | Resolved | The bowtie is added, and the BFP characterization of extremal graphs is mentioned. My optional suggestion to say how G_k arises in that characterization was not taken up, which is fine. New: the Farley–Proskurowski attribution has no reference (N2). |
| m8 | Resolved | (i) C_4 for every nonempty S; (ii) "ratios of edge differences of unbounded height"; (iii) "if degenerate"; (iv) the explicit G_4 example. All correct. |
| m9 | Resolved | The Fig 3 caption explains the blue edges. G_6 is redrawn in the Fig 2 projection, with dotted missing edges and a shaded route cycle, which is correct. The Fig 4 vertex labels fix the orientation. The Fig 2 caption nit (D_1 has no switch edge) is unchanged but harmless (N13). |
| m10 | Resolved; (iii) declined | (i) Brešar 2000 is described as in zbMATH. (ii) Klavžar–Peterin is corrected. Declining (iii), the remark on D_d + 0^d1^d, is acceptable: it was optional, and nothing in the paper depends on it. |
| m11 | Resolved | The one-arm sentence, with its vertex count, is in §1.1. |
| m12 | Resolved | Covered by the new Lemma 4.4, where the constancy step is spelled out. |
| Typos | Resolved, one declined | All done. Keeping π = (x,y) in Lemma 4.1 and Thm 4.2, next to π = (π_1, π_2) in §2.4 and Prop 7.4, is acceptable, because each proof introduces its notation explicitly. A related leftover is "injective drawing" in §1.4 (N10). |

#### 3. Line-by-line check of the new graph theory

##### 3.1 Proposition 3.7(ii)

Correct.
- The vertices of G_k lie in {0,1}^a × {0,1}^b (Def 3.3), and arm edges change one coordinate. So the parity of the number of ones properly 2-colours the arms.
- ℓ has a ones and r has b ones.
  - For even k, a = b + 1, so the closing edge respects the colouring.
  - For odd k, a = b, and every route cycle has the odd length k.
- **Triangle-freeness for k ≥ 4.** A triangle must use the closing edge. A common neighbour of ℓ and r lies in both arms, so it is o, and o is not adjacent to ℓ = 1^a since a ≥ 2.
- G_4 ≅ K_{2,3} with parts {o, ℓ} and {a_1, a_2, r}.

##### 3.2 Proposition 3.7(iv)

Correct.
- **Paths in D_d.** A bottom–top path uses an odd number of the two switch edges, hence exactly one.
  - If it uses ss′, the part before it goes from s to s, so ss′ is the first edge.
  - Otherwise t′t is the last edge.
  - Induction gives d edges.
- **Cycles in D_d.** A cycle meeting both layers uses both switch edges and is the union of two s–t paths, so it has 2d edges. Cycles inside a layer are handled by induction.
- **Cycles in G_k.**
  - A cycle inside one arm has at most 2a ≤ k edges.
  - Otherwise the cycle uses ℓr, because the arms share only o. The rest is an ℓ–o path in arm A followed by an o–r path in arm B, so the cycle has a + b + 1 = k edges.
- **Optional clarifications (N11):**
  - The first claim implies that the bottom–top paths of D_d are exactly its routes: they have d edges, so each coordinate changes once, from 0 to 1. Hence the cycles of G_k through the closing edge are exactly the route cycles.
  - For even k, arm A also contains cycles of length 2a = k that are not route cycles. G_4 has three 4-cycles, two of them route cycles. G_6 has twelve 6-cycles, eight of them route cycles. The paper never claims otherwise, and Prop 7.4 is explicit about all cycles versus route cycles.

##### 3.3 Lemma 4.1(b) and Theorem 4.2

- **The new proof of (b) is correct.** Suppose x(s) = x(t).
  - If t′t were horizontal, (a) for L_0 would put a vertex of L_0 at π(t).
  - If ss′ were horizontal, (a) for L_1 would put a vertex of L_1 at π(s).
  - Both contradict (∗). So both switch edges are vertical, and (b) for the layers finishes the proof.
- Proving (b) before (a) at each level is fine, since (b) at level d uses only (a) and (b) at level d − 1.
- The base-case wording is fixed. Theorem 4.2 is unchanged and correct.

##### 3.4 Remark 4.3

Correct.
- Both directions hold: a product embedding is a rook embedding, and a rook embedding is an embedding into K_X □ K_Y.
- With "nontrivial" meaning that both projections have at least two vertices, rook-rigid ⇔ S-prime holds for all graphs. For example, 2K_1 is neither.
- The simplified description of basic S-prime graphs is exactly what Prop 4.7 proves.
- I could not check these attributions: the meaning of "S", "quasiprime", Lamprey–Barnes 1995, and KLP Cor. 5. See also N7.

##### 3.5 Lemma 4.4, Corollary 4.5 and the sentence on KLP Cor. 2

- **Lemma 4.4 is correct.**
  - π is injective. The second coordinate separates V_1 from V_2. Within V_2, matching partners are distinct and lie in V_1, while uncovered vertices keep their own names.
  - Edges inside V_1 or V_2 are horizontal, and matching edges are vertical.
  - The second coordinate is not constant.
  - If the first coordinate were constant, then V_1 = {u} and every vertex of V_2 would be matched to u. Then |V_2| = 1 and |V| = 2.
- **Corollary 4.5** follows.
- The sentence after Cor 4.5 needs care (N3).

##### 3.6 Remark 4.6

- **The bound.** It and its application to rook-rigid graphs with at least 3 vertices are correct. G_k is extremal because N(k) is odd and M = 3(N − 1)/2.
- **The bowtie** is a correct example.
  - It has no matching cut: each triangle lies on one side of any matching cut, and both triangles contain the common vertex.
  - The cut vertex gives a non-collinear rook embedding: one triangle on a row, the other on a column.
  - "The converse fails" is vague (N4).
- **A_n as described.**
  - It has 2n − 1 vertices and 3n − 3 edges: one vertex of degree n, n of degree 2 and n − 2 of degree 3.
  - A_3 ≅ K_{2,3}, with parts {a, y_2} and {x_1, x_2, x_3}.
  - The explicit map A_4 → G_5 is an isomorphism. I checked all nine edges by hand and by computer.
  - By computer, the described A_n is rook-rigid and basic for 3 ≤ n ≤ 7, consistent with the cited KLP Thm 6. I could not compare the description with KLP's text.
- **The max-degree argument** is correct.
  - The maximum degree of G_k is deg o = a + b = k − 1, since ℓ has degree a + 1 and every other vertex at most a.
  - (N + 1)/2 = 2^{a−1} + 2^{b−1}. This equals k − 1 at k = 5, which is why A_4 ≅ G_5 is possible, and exceeds k − 1 for k ≥ 6.
- The Farley–Proskurowski attribution: see N2.

##### 3.7 Proposition 4.7

Correct in every step. What I checked:

- **φ identities.**
  - φ(K_2) = −1 and φ(G_k) = 2M − 3N + 3 = 0.
  - Gluing at one vertex adds the φ values; gluing at two vertices adds them plus 3; a disjoint union adds them minus 3.
  - These identities need that no two edges merge, which holds in every use. s = 0^d and t = 1^d are non-adjacent for d ≥ 2. o and ℓ are adjacent only for k = 3, and then the edge oℓ lies only in arm A.
- **Step 1.**
  - Each terminal path is either ss′ followed by a terminal path of L_1, or a terminal path of L_0 followed by t′t.
  - The two parts share exactly s and t, so φ(P) = φ(Q_0) + φ(Q_1) + 1, with equality in the bound only for Q_ε = L_ε.
  - If only one part occurs, φ ≤ −2.
- **Step 2.**
  - A 2-connected Z meeting both layers has no bridge, so it uses both switch edges.
  - Every edge lies on a cycle through ss′, because any two edges of a 2-connected graph lie on a common cycle.
  - Such a cycle is the union of two terminal paths, so Step 1 applies.
- **Step 3.**
  - Arm A and A′ (arm B plus the closing edge) are edge-disjoint and share exactly o and ℓ.
  - Since ℓ has degree 1 in A′, a 2-connected Z inside A′ lies in arm B.
  - In the mixed case, every edge lies on a cycle through o and ℓ. Such a cycle consists of a terminal path of arm A and a terminal path of arm B followed by rℓ.
  - So Z = P_A ∪ (Q_B + rℓ), glued at {o, ℓ}, and φ(Z) = φ(P_A) + φ(Q_B) + 2 ≤ 0, with equality only for Z = G_k.
  - For k = 3 the step is vacuous.
- **Step 4.**
  - The blocks of a proper subgraph are bridges (φ = −1) or 2-connected proper subgraphs (φ ≤ −1).
  - A connected graph is built from its blocks by one-vertex gluings along the block tree, and blocks share no edges.
  - So every component with an edge has φ ≤ −1, edgeless components have φ = 0, and each extra component lowers φ by 3.
  - This gives |E(H)| ≤ (3|V(H)| − 4)/2 < 3(|V(H)| − 1)/2.
- **Use of BFP and Lemma 4.4.**
  - If H had no matching cut, BFP would give |E(H)| ≥ ⌈3(|V(H)| − 1)/2⌉, a contradiction.
  - Edgeless subgraphs with at least 2 vertices have the empty matching cut.
  - With at least 3 vertices, Lemma 4.4 (contrapositive) excludes rook-rigidity.
  - Together with Thm 4.2 and the definition in Remark 4.3, G_k is basic S-prime.
- **Nits:** see N6.

##### 3.8 Section 9

- **Prop 9.1(i).** The new sentence and its proof are correct.
- **Prop 9.2.**
  - (i) is correct for every nonempty S. The four values are distinct exactly when t ∉ {0, ±1}, and the ratio t has unbounded height.
  - (ii) is correct. There are k distinct values: k − 3 distinct even powers of 2 (since m ≥ k − 3), then 0, 1 and the odd number 1 + 2^m. The k differences lie in U, and the ratio of the first two has height 2^m. For k = 4 this is (i) with t = 2^m.
  - (iii) is correct.
- **Mechanism paragraph.** Correct. The map (g, f − g) is injective because f is. It is not collinear because both colour classes are nonempty and all differences are nonzero.
- **G_4 example.** Correct.
  - The values 0, 1, 3, 4, 2 give edge differences in {±1, ±2, ±4}.
  - One route cycle has differences (1, 2, −1, −2), which is degenerate.
  - The other has differences (4, −1, −1, −2); all its proper subsums are nonzero.
- **§9.3, parity.** Correct.
  - After clearing odd denominators the terms are odd integers, so zero sums have even length.
  - Hence realizable graphs are bipartite, and odd k is excluded by Prop 3.7(ii).
  - I did not check the citations of Ruzsa and of Ćustić–Hajdu–Kreso–Tijdeman.

##### 3.9 §1.5 and §11.3

- "G_3 and G_4 are the only basic S-prime graphs on at most six vertices" is true. I confirmed it by an exhaustive search that does not use BFP (Section 6). I could not check the location [KLP, §3].
- "G_5 is a member of the KLP family" is true (A_4).
- For k ≥ 4, {o, ℓ} separates the interior of arm A from the rest, so G_k has connectivity exactly 2. Correct.
- The Klavžar–Peterin wording is now accurate, as far as I verified in round 1.
- Brešar: see Section 5, N8 and N9.

##### 3.10 Figures 2–4

- **Figure 2** is unchanged apart from the renaming, and correct.
- **Figure 3, G_4 and G_5:** correct. Blue marks the two switch edges of each D_2 and the single edge of D_1.
- **Figure 3, G_6:** correct.
  - Arm A is the D_3 of Figure 2, mirrored. The diagonal direction is the first coordinate.
  - The blue diagonals are s_0 at o and s_1 at ℓ. The dotted diagonals are the missing cube edges 001–101 and 010–110.
  - The shaded cycle is a route cycle of length 6: s_0, two layer edges of L_1 up to ℓ, the closing edge, then the arm-B route traversed back to o (a layer edge of L_1, then the switch edge s_0).
  - An L_0 edge crosses an L_1 edge twice at points that are not vertices. These crossings come from the standard cube projection and occur in Figure 2 as well. With the common projection they no longer mislead.
- **Figure 4:** correct.
  - The f-values 0, 1, 1 + t, t map to (0,0), (1,0), (1,t), (0,t).
  - Red edges are horizontal and blue edges vertical.
  - The vertex labels settle the orientation question from round 1.

#### 4. New issues, with locations and suggested fixes

**To fix before submission (each is a one-line change):**

- **N1. PDF outline, Section 3 (p. 7).** The bookmark reads "3. The graphs C_d and G_k", because the second argument of `\texorpdfstring` is still `C\_d`. Change it to `D\_d`.
- **N2. Remark 4.6 (p. 11).** "This bound goes back to Farley and Proskurowski" has no reference. The BFP abstract I read in round 1 presents the bound as proved by BFP.
  - If an earlier Farley–Proskurowski paper is meant, cite it and adjust "BFP proved it". Take the reference from BFP's bibliography; I have not verified it.
  - Otherwise delete "goes back to Farley and Proskurowski".
- **N3. Sentence after Cor 4.5 (p. 11).** "There it is stated for connected graphs; the graph K_2 … shows that at least three vertices are needed." This implicitly says that KLP Cor. 2 is false for K_2.
  - Check whether KLP have a standing assumption that excludes K_2, and if so, say so.
  - If not, use neutral wording: "[KLP, Cor. 2] states this for connected graphs. We use it without assuming connectivity. The hypothesis of at least three vertices cannot be dropped: K_2 is rook-rigid and has a matching cut."
- **N4. Remark 4.6 (p. 11).** "The converse fails" does not say which converse. Suggested wording: "Conversely, a graph without a matching cut that attains the bound need not be rook-rigid: …". The bowtie needs no citation; the cut-vertex argument is one line.
- **N5. §10.4 (p. 23) and Appendix A (p. 25).** Both say that "the series-parallel structure" was checked for k ≤ 16.
  - The script tests the two-terminal series-parallel property only for the arms D_d with d ≤ 10. For G_k it tests K_4-minor-freeness, 2-connectedness and the span of the route cycles.
  - I ran the script's own `two_terminal_sp` on G_k with terminals o and ℓ for 3 ≤ k ≤ 16. It passes, and it correctly rejects two negative controls: K_4, and the Wheatstone bridge (K_4 minus an edge, with its two degree-2 vertices as terminals).
  - Add that assertion to the script, or describe the check precisely.

**Recommended:**

- **N6. Proof of Prop 4.7 (pp. 12–13).**
  - (a) "If H arises from edge-disjoint graphs H_1 and H_2 by identifying …": separate graphs are trivially edge-disjoint. Write "If H = H_1 ∪ H_2 with no common edge and exactly one (two, no) common vertices", which is how the identities are used.
  - (b) "These are paths in the undirected sense, not necessarily routes": by Prop 3.7(iv) every terminal path has d edges, so it is a route. Replace with "by Proposition 3.7(iv) they are exactly the routes, but we do not use this", or delete.
  - (c) Optional: state the bound |E(H)| ≤ (3|V(H)| − 4)/2, which is what the proof gives.
- **N7. Remark 4.3 (p. 11).** The claim that rook-rigid ⇔ S-prime for all graphs depends on the exact wording of KLP's definition.
  - Under the other common gloss, "whenever G is a subgraph of a nontrivial product, it is a subgraph of a factor", 2K_1 is S-prime but not rook-rigid (round-1 m5).
  - Compare the paraphrase with KLP's text. If in doubt, add that all formulations agree for connected graphs, and that only connected graphs are used.
- **N8. The Brešar disclaimer appears three times:** in §1.5 (p. 5), after Prop 4.7 (p. 13) and in §11.3 (p. 24). See Section 5; at most one occurrence should remain.
- **N9. §1.5 and §11.3.** Only the 2000 announcement is described ("S-prime graphs of connectivity 2"). The catalogue record of the 2004 paper I saw in round 1 describes characterizations of *basic* S-prime graphs, including those of connectivity 2, with several infinite families. That is precisely the property of Prop 4.7, so the description should be made precise once the paper has been read.
- **N10. §1.4, Method (p. 4).** "an injective drawing of G_k in the plane with only horizontal and vertical edges" has the same problem as the round-1 abstract wording: in graph drawing, edges may not pass through vertices, which would weaken the statement. Use the abstract's new wording: a placement such that adjacent vertices share a row or a column.

**Optional:**

- **N11. Prop 3.7(iv).** Add the two clarifications from Section 3.2.
- **N12. Question 12.1.** One sentence would sharpen the question:
  - By Prop 7.4(b), with S containing all primes below N, any connected G for which part (b) holds for all admissible U is rook-rigid.
  - By Lemma 4.4 and the BFP bound, such a G has at least 3(N − 1)/2 edges, and G_k attains this.
  - So the "or edges" variant reduces to the number of vertices.
- **N13. Figure 2 caption (p. 7).** The D_1 edge is blue, but Def 3.1 defines switch edges only for d ≥ 2. Suggested: "Edges that change the first coordinate are blue (for d ≥ 2 these are the switch edges)". This matches the Figure 3 caption.

#### 5. Brešar 2004: must it be settled before submission?

In my view, yes. The explicit statement is honest and better than silence, but it should not be the final state of a submitted paper.

1. **It is the directly relevant paper.**
   - For k ≥ 4, G_k is a basic S-prime graph of connectivity 2. The paper itself says that G_k "falls under this characterization".
   - According to the catalogue record I read in round 1 (I have not seen the paper itself), Brešar 2004 gives characterizations of basic S-prime graphs. These include a structural characterization of those of connectivity 2, together with several infinite families.
   - Whether G_k belongs to one of these families, or whether Prop 4.7 follows directly, is exactly what the paper leaves open.
2. **The graph statements are prominent.**
   - The abstract calls G_k "a basic S-prime graph with the smallest number of edges possible".
   - Thm 1.1 states the minimality.
   - §1.5(2) claims "a short proof that every G_k is rook-rigid and minimal with this property".
   - A referee with a graph-theory background will look at Brešar first. It is better for the authors to find G_k there now than for a referee to find it later.
3. **The cost is low.** It is a ten-page article in Discrete Mathematics (2004), available through a university library, by interlibrary loan or as a copy from the author. A sentence saying that the authors could not consult such a paper reads as unfinished work.
4. **It does not block the mathematics.** Thm 4.2 and Prop 4.7 have complete, self-contained proofs, and nothing in the paper depends on their novelty. At most the wording changes.

**After reading the paper:**
- Suppose G_k, a family containing it, or a criterion from which its basic S-primeness follows directly appears there. Then:
  - credit it in Remark 4.6, §1.5(2) and §11.3;
  - present Thm 4.2 and Prop 4.7 as short self-contained proofs of known facts.
- Otherwise, replace the three disclaimers with one sentence saying how G_k relates to Brešar's characterization.

**Fallback if the paper truly cannot be obtained before submission:**
- Keep one neutral sentence in §11.3 and delete the other two disclaimers. For example: "Brešar [2000, 2004] gave characterizations of (basic) S-prime graphs of connectivity 2. Since G_k has connectivity 2 for k ≥ 4, its S-primeness and minimality might also be derived from that work; we give direct proofs."
- Reword §1.5(2) so that it claims the short proofs, not the facts.
- Mention the open check in the cover letter.

For a number-theory journal this fallback is acceptable but weak. For a combinatorics venue I would not submit without the check.

#### 6. Computer checks

All runs used only the Python standard library and were done in my scratch folder.

- **The authors' script.** I re-ran `graph_checks.py` with argument 7. It passes in about 35 s, and its output matches the supplied log.
  - The new function `longest_cycle` is an exhaustive depth-first search. It is correct.
  - The new function `proper_subgraph_bound` covers all nonempty proper edge sets. This suffices, because each isolated vertex lowers φ by 3. It is correct.
  - For the scope of the series-parallel check, see N5.
- **D_d for d ≤ 8.** All bottom–top paths have exactly d edges. There are 2^{d−1} of them, the number of routes.
- **G_k for 3 ≤ k ≤ 11, with all cycles enumerated.**
  - The maximum cycle length is k.
  - The cycles through the closing edge are the 2^{k−3} route cycles.
  - For even k there are further k-cycles in arm A. For k = 4, 6, 8 and 10 there are 3, 12, 48 and 192 cycles of length k, against 2, 8, 32 and 128 route cycles.
- **A_n as described in Remark 4.6, for 3 ≤ n ≤ 7.**
  - The vertex and edge counts and the degree sequences are as stated.
  - Each A_n is rook-rigid and basic. I tested all proper subgraphs on at least 3 vertices, using that adding edges preserves rook-rigidity.
  - A_3 ≅ K_{2,3}, and the explicit map A_4 → G_5 is an isomorphism.
- **Small basic S-prime graphs.** I tested all 2-connected labelled graphs on 3, 4, 5 and 6 vertices (1, 10, 238 and 11,368 graphs).
  - Up to isomorphism, the only basic S-prime graphs among them are K_3 and K_{2,3}.
  - This does not use BFP. Restricting to 2-connected graphs loses nothing, because a rook-rigid graph with at least 3 vertices is 2-connected: two components, or the two sides of a cut vertex, can be placed on a row and a column.
- **From round 1, still applicable** (my own code):
  - G_k is rook-rigid and basic for k ≤ 8.
  - The maximum of φ over all proper nonempty edge subsets is −1 for k ≤ 7.

#### 7. What I did not check

- **Literature locations and wording**, which I could not see in this round:
  - KLP §2, §3, Cor. 2, Cor. 5 and Thm 6, and "S stands for subgraph";
  - Lamprey–Barnes 1981 ("quasiprime") and 1995 ("basic S-prime");
  - the exact statement of BFP, and any Farley–Proskurowski paper;
  - Ruzsa Thm 3.1 and p. 678, and Ćustić–Hajdu–Kreso–Tijdeman Thm 1.2;
  - the Diestel chapter references.

  My statements about Brešar rest on the catalogue records I read in round 1. I did no new web lookups.
- **Outside my remit:** the number-theoretic sections and the Lean formalization, except where Section 9 involves graphs.

*Process note:* I changed no files outside my scratch folder. Nothing was downloaded or sent anywhere.


### Referee report C, round 2

**Scope:** how the revised manuscript presents and supports its Lean 4 formalization. This covers:
- Section 1.4;
- Section 10 with Table 1;
- Appendix A;
- the edge order in Section 8;
- the audit file, the two Lean scripts and the edge-list comparison.

I did not re-referee the mathematics.

#### Summary and recommendation

The revision resolves the substance of all four major points of round 1:
- every Table 1 name now resolves;
- the missing audit lemmas and a fully written-out form of Theorem 1.2 are proved;
- the over-stated rows are corrected;
- `verify_audit.sh` now enforces the hygiene and axiom claims of §10.1 instead of just printing output.

Everything the paper says about the formal development that I could test is true, with three exceptions:
- one wrong sentence, the §10.2 paraphrase of `supported_iff_smooth`, which drops a hypothesis (N2);
- a few imprecise descriptions (N7, N8).

The main open item is publication. At the commit cited in Appendix A, the repository does not contain `experiments/009/paper`. So the audit file, the scripts and the Python checks are not yet where the paper says they are (N1).

The scripts also have three small robustness problems (N3–N5):
- a bytecode cache is written into the source tree;
- compiler errors are swallowed;
- the version is checked in a different directory from the one where the build runs.

**Recommendation from the formal-verification side: minor revision.**
- N1 and N2 must be fixed.
- N3–N5 take a few lines each.
- The rest is optional polish.

#### What I ran

All runs used Lean 4.24.0 (commit 797c613e) on macOS arm64.

- **`verify_audit.sh`**, with the documented `ELAN_TOOLCHAIN` command, run twice:
  - once on a scratch copy;
  - once from `experiments/009/paper` in the repository working copy provided.

  Both runs passed in 12.9 s wall-clock. Neither left anything in `TMPDIR`, and the working copy's `git status` was unchanged. The 68 axiom lines are identical to those in the authors' run log.
- **`verify_arcs.sh`** on a scratch copy. It passed in 12.0 s, with 3, 6, 9, 15, 21, 33, 45 and 69 edges for k = 3..10. I did not run it in the working copy, because it writes a bytecode cache there (N3).
- **The three Python commands of Appendix A**, on a scratch copy. All passed, in about 37 s, 2 s and 32 s.
- **Table 1 names:** `#check @Bridge.<name>` for all 43 (name, File) pairs, plus a check that each name is declared in the stated file.
- **My own edge check:** a dump of `arcs k` for 3 ≤ k ≤ 14, compared with a non-recursive description of Definitions 3.1 and 3.3 and with the order worded in §8.
- **Negative tests:**
  - five corrupted edge dumps against `compare_arcs.py`;
  - four corrupted variants of `Audit.lean` and two toolchain mix-ups against the scripts;
  - a check that the compile flags take effect.
- **The §10.3 listing:** a token comparison with `Main.lean`.
- **Git:** read-only inspection only (`status`, `log`, `ls-tree`, `branch -a`, `check-ignore`, all with `--no-optional-locks`).

#### 1. Status of the round-1 points

| Point | Status | Justification |
|---|---|---|
| M1, Table 1 names | Resolved | The convention name (File) = `Bridge.name` in `File.lean` is stated in §10.1 and in the caption. All 43 pairs are declared in the stated file and resolve with `#check`. |
| M2, audit lemmas | Resolved, apart from one sentence | `qunits_iff_admissible`, `supported_iff_smooth`, `sUnits_ok` and `main_transfer_conventional` are new and correct; no line of the round-1 audit file was changed. `Sparse` versus Defs 3.1/3.3 is now honestly described as inspection plus a computer check. The §10.2 paraphrase of `supported_iff_smooth` omits primality (N2). |
| M3, rows for Lemmas 3.5, 3.6, 5.3 (now 5.4) | Resolved | Each row now says exactly what is formal ("(i) is the definition", "(ii) only the number of edges", "odd head", "edges of W_k", "terms up to sign"). The uncovered parts are named in the row or in §10.4. See §8 below for a correction to my own round-1 remark. |
| M4, reproducibility and enforcement | Partially resolved | (d) Resolved: all 22 files are scanned, the build treats warnings as errors with autoImplicit off, and all 68 axiom reports are gated. (b) Mostly resolved: both scripts refuse other versions, and the documented commands select 4.24.0. (c) Partly resolved: the checkpoint is pinned by commit and SHA256SUMS (verified), but the audit file and scripts are not. (a) Not resolved: `experiments/009/paper` is in no commit (N1). |
| m1, §10.3 is conditional | Resolved | It says the result is conditional, that no formal instance exists and that Φ_j and Ψ were never run. The non-vacuity example is correct and matches my round-1 formal probe. |
| m2, ASCII listing | Resolved | The `alltt` listing is token-identical to `Main.lean` (121 tokens), with no leftover LaTeX. |
| m3, edge order | Resolved | §8 states the order, and it is the order of `arcs`/`switches`. `verify_arcs.sh` confirms it for k ≤ 10, my own check for k ≤ 14. |
| m4, missing citations | Mostly resolved | All requested names were added. `switches_nodup`, which Lemma 3.2(i) needs as a count, is still not cited (N6). |
| m5, §10.4 incomplete | Resolved | Every item I listed is now present, plus the new results. Small residues are in N9. |
| m6, Remark 3.8 | Resolved | It now says the formal placement lemma is stated for W_k and restricted to G_k. |
| m7, integer β and α | Resolved | Theorem 1.2 now says "Let β ≥ 1 be an integer" and "Let α ≥ 1 be an integer". The constants match `main_transfer_conventional`. |
| m8, integer form | Resolved | It is marked on the rows for Lemmas 5.2 and 5.4, their combination, Lemmas 6.1 and 7.1, and the proof of (b). |
| m9, generality | Resolved | "every admissible U", "every d ≥ 0", "every k" and "needs 2 ∈ S, not primality" are all correct. |
| m10, autoImplicit | Declined; acceptable | All 22 files compile under `-DautoImplicit=false -DrelaxedAutoImplicit=false`. I checked that these flags take effect: a file with an auto-bound implicit fails under them. So no statement relies on auto-bound implicits, and leaving the checksummed checkpoint untouched is reasonable. |
| m11, `verify_lean.sh` builds inside the checkout | Declined; acceptable | Appendix A now says so explicitly. The documented route uses the scripts that build in a temporary directory, and nothing was left in `TMPDIR`. `verify_arcs.sh` does write into the source tree, though (N3). |
| m12, unused declarations and wording | Resolved | `collision` and `height_equivalence` are mentioned and described accurately. Rational, Equivalence and Fixed are named, and the Lean commit is given. |

A note on the response letter: it lists `vertexList_all`, `vertexList_nodup` and `sparse_irrefl` among the M2 additions. These three were already in the round-1 audit file and are now cited. Only four theorems are new.

#### 2. Section 10.1

All claims hold:
- **Files and sizes.** There are 21 checkpoint files with 2770 lines, and an audit file with 637 lines. Everything is in namespace `Bridge`, and the files import only `Std` and each other.
- **Lean version.** It is Lean 4.24.0, commit 797c613e. With 4.33.1 selected, both scripts stop with "this script needs Lean 4.24.0".
- **Forbidden tokens.** The list in the paper is a subset of the script's list. The script also rejects `initialize`, `run_cmd`, `run_elab`, `run_meta`, `eval`, `reduceBool`, `ofReduceBool`, `debug` and `@[`. None of these occurs in the 22 files.
- **Axiom reports.** There are 68 `#print axioms` reports: 44 in `Audit.lean` and 24 in the checkpoint. They cover 54 distinct declarations, and each declaration has a consistent axiom set:
  - 4 use no axioms;
  - 2 use propext only;
  - 11 use propext and Quot.sound;
  - 37 use all three.
- **Coverage.** All 43 Table 1 declarations are among the 54.
- **Axiom-free declarations.** They are exactly `corner_lemma`, `sparse_prime`, `rigid` and `sparse_edge`, as stated.
- **Smoke tests.** `Smoke.lean` has 18 `#guard` lines; the paper's description of them is imprecise (N7).

Negative tests of `verify_audit.sh`, each on a variant of `Audit.lean` in scratch:
- **`sorry`:** rejected by the scan.
- **`decide +native`:** passes the scan, but is rejected by the axiom gate (`Lean.ofReduceBool`, `Lean.trustCompiler`).
- **`#print axioms` inside a block comment:** rejected by the count check ("expected 69 axiom reports, found 68").
- **A one-line type error:** rejected, but with no message at all (N4).

So the decisive safeguard is the axiom gate, not the word list. As implemented, the gate is sound: an unexpected axiom, unexpected output or a missing report each makes the script fail.

#### 3. Table 1, row by row

All 43 names resolve as `Bridge.<name>` in the stated file. No Correspondence entry is overstated. One row is under-cited (Lemma 3.2), and one relies on the row below it (counts).

| Row | Check |
|---|---|
| Thm 1.2(a) | Accurate. `main_transfer_conventional` has the bound (4^j(4β))^j = (4^{j+1}β)^j, injective realizations along `Sparse`, heights as num/den bounds, nondegeneracy over positions (`Sublist`), and U given by its four closure properties. |
| Thm 1.2(b) | Accurate: (4α)^{edgeCount k} = (4α)^M. |
| Thm 1.2 for U_S, j = k | Accurate. `fixed_transfers` assumes only 2 ∈ S; for a general list, `Supported S` is the group generated by −1 and S. |
| Cor 1.3 (i)⇔(ii) | Accurate. `rational_equivalence` plus `fixed_iff` give ∃N FixedBound ⇔ ∃N QEqBound. |
| Cor 1.3 (i)⇒(iii) | Accurate, including "(iii) itself is not stated". |
| Cor 1.4 | Accurate. `all_lengths` assumes `Primes S` and 2 ∈ S, as Cor 1.4 does. |
| admissible sets, U_S | Accurate. `supported_iff_smooth` and `unit_correct` both assume `Primes S`, and U_S is only defined for primes. The §10.2 paraphrase is not accurate (N2). |
| heights, nondegeneracy | Accurate. "Lemma 2.1(iii) only" refers to heights; `qminimal_iff` is exact for nondegeneracy (optional rewording, N9). |
| counts | Accurate for vertices (`vertexList_all`, `vertexList_nodup`, `vertex_count`). The edge count of G_k also uses `arcs_complete` and `arcs_nodup` from the next row (N6). |
| edges of G_k | Accurate. `arcs_complete` is (p,q) ∈ arcs k ↔ Sparse p q, so the computer comparison of `arcs k` also tests `Sparse`. |
| Lemma 3.2 | Accurate for (ii) ("in a weighted form"). For (i), `switch_count` gives a list length, and `switches_nodup` (Audit) is needed to make it the number of edges (N6). |
| Lemma 3.5 | Accurate. |
| Lemma 3.6 | Accurate. |
| Lemma 4.1 | Accurate ("every d ≥ 0"); axiom-free. |
| Thm 4.2 | Accurate ("every k"); axiom-free. |
| Lemma 5.2 | Accurate ("integer form, odd head"). |
| Lemma 5.4 | Accurate. |
| Lemmas 5.2 and 5.4 combined | Accurate. The chain is `sparse_recovery` → `generic_bound` (Bounds) → `gap_balance` → `graph_to_short` → `height_through`, i.e. part (a). |
| Lemma 6.1 | Accurate (integer form). |
| Lemma 7.1 | Accurate (integer form). The hypothesis `Gap U (4*N)` is the lemma's 4α-closedness. |
| proof of (b) | Accurate. |

The sentence after the table is also accurate:
- `collision` builds a shorter minimal equation, as in Case 2 of Lemma 6.1;
- `height_equivalence` is the integer form of (i)⇔(ii).

#### 4. The new audit lemmas against §10.2

- **`qunits_iff_admissible`** is exactly "a predicate is a QUnits iff it is admissible".
- **`supported_iff_smooth`** is stated only for a list of primes: `Primes S → (Supported S q ↔ q ≠ 0 ∧ Smooth S |num q| ∧ Smooth S (den q))`.
  - §10.2 asserts the first half of its sentence for arbitrary S, and that is false. For S = [2, 6], 3 = 6/2 lies in `Supported S`, but 3 is not a product of elements of S.
  - `Fixed.lean` itself correctly describes `Supported S` as the group generated by −1 and S (N2).
- **`sUnits_ok`** holds by `rfl` and is fine.
- **`main_transfer_conventional`** is correct (see the Table 1 check above).
  - "All auxiliary predicates unfolded" is true for QUnits, FixedBound, QEqBound, QNear and QMinimal.
  - G_k remains `Nodes`/`Sparse`/`edgeCount`, which is reasonable.
  - `all_lengths_conventional` additionally keeps `Supported S`, `differences (arcs k)` and `solveTerms`/`solveGraph` (N8).
- **`vertexList_nodup`, `sparse_irrefl`, `sparse_asymm`, `qnear_iff`, `qminimal_iff`:** correct as described. The hypothesis `A k ≠ []` of `sparse_irrefl` holds for k ≥ 3.

#### 5. verify_arcs.sh and compare_arcs.py

- **What is tested.** `ArcsDump.lean` prints `arcs k` for k = 3..10, one oriented edge per line. `compare_arcs.py` requires exactly the blocks 3..10. For each block it requires list equality with the expected list: the closing edge, then arm A, then arm B, each arm built recursively.
  - List equality covers the edge set, orientation, multiplicity and order.
  - Since `arcs_complete` is an equivalence with `Sparse`, this also tests `Sparse`.
  - So the scripts test what §10.2 and Table 1 say they test.
- **Rejection.** All five corrupted dumps were rejected:
  - two adjacent edges swapped;
  - one edge reversed;
  - the k = 10 block removed;
  - one edge replaced by a duplicate of another;
  - one vertex altered.
- **Independence.** The expected list comes from `graph_checks.corner_edges`. That is a recursive transcription of the same shape as `switches` (switch edges at bottom and top, then layer 0, then layer 1), written by the same authors.
  - It catches transcription and encoding slips, but not a misreading of Definition 3.1 shared by both implementations. Definition 3.1 is short, so I consider that risk small.
  - To close the gap, I compared my own dump for 3 ≤ k ≤ 14 with a non-recursive description obtained by unrolling Definition 3.1: an edge of D_d changes one coordinate t from 0 to 1, and the coordinates after t are all 0 or all 1. I also compared it with the order worded in §8.
  - Everything agrees: the edge set, the orientation, the order, |V| = N(k) and |E| = M(k) (up to 285 edges at k = 14), with no reversed pairs.
  - So the paper's claim is correct, though "independent implementation" is slightly generous. A closed-form set check of a few lines in `compare_arcs.py` would make it fully independent (N10).
- **Evaluation path.** The dump uses compiled evaluation (`#eval`), not the kernel. That is acceptable for a test, since the modules contain no `implemented_by` or `extern`.
- **Problems:** the bytecode cache in the source tree (N3) and hidden compiler output (N4).

#### 6. Section 10.4, and claims elsewhere

**§10.4 is now complete.** It lists:
- Lemma 4.4, Cor 4.5, Prop 4.7, Rem 4.3 and Rem 4.6;
- Rem 5.3, Prop 7.4 and Rem 7.5;
- Prop 3.7(ii)–(iv), including the cycle lengths of (iv);
- Lemma 3.5(iii) and route-cycle spanning;
- Lemma 2.1(i),(ii) for rationals;
- the §2 facts, including "U_S admissible only if 2 ∈ S";
- Example 6.3 and the §9 examples;
- Remarks 6.2, 7.2 and 8.1;
- the finiteness theorems.

Remark 7.3 comments on the proofs and needs no entry. The computer checks quoted in §10.4 and Appendix A agree with the summary line printed by `graph_checks.py`, which passes.

**No overclaims elsewhere.** The following are all consistent with the Lean files:
- the abstract (transfer theorems, rook-rigidity, list conversion);
- §1.4, including "The text of this paper as a whole has not been machine-checked" and the accurate sentence on the graph;
- Remark 3.8;
- Remarks 6.2 and 7.2 ("not part of the formal development");
- §8;
- §11 ("the proof of Theorem 4.2 is formalized").

The graph-theoretic claims in the abstract (basic S-prime, fewest edges) are not presented as formal. Small residues are listed in N9.

#### 7. New issues

N1 and N2 must be fixed. N3–N5 are small but should be fixed. N6–N9 are minor, and N10 is optional.

##### N1. The audit material is not in the repository (Appendix A, p. 25)

- At HEAD dc7cc260, the commit Appendix A cites, `experiments/009/paper` is untracked in the working copy. It is absent from every local and remote-tracking branch.
- In the working copy, `lean/` and `checks/` are byte-identical to the review package. But `paper/main.tex` and `main.pdf` are an older version of the manuscript (72 kB versus 105 kB of LaTeX).
- So "The audit file, the scripts and the sources of this paper are in experiments/009/paper" is not yet true of any commit, and nothing pins `Audit.lean` or the scripts.
- I could not check the live GitHub repository.

**Fix:**
- commit the directory with the revised sources;
- cite that commit in Appendix A;
- list SHA-256 sums for `Audit.lean`, `ArcsDump.lean` and the scripts, for example in SHA256SUMS.

##### N2. The §10.2 paraphrase of `supported_iff_smooth` drops primality (§10.2, p. 21, second audit bullet)

**Suggested wording:** "`Supported S` is the multiplicative group generated by −1 and the entries of S. If S is a list of primes, it consists of the nonzero rationals whose reduced numerator and denominator are products of elements of S; that is, it is U_S."

##### N3. `verify_arcs.sh` writes into the source tree

- `python3 -I` does not imply `-B`. When `compare_arcs.py` imports `graph_checks`, Python writes `checks/__pycache__/graph_checks.cpython-*.pyc`.
- Nothing in the repository ignores this file.
- This contradicts the script's "leaves nothing behind" and the spirit of Appendix A.

**Fix:** use `python3 -B -I`, or copy the two Python files into the temporary directory.

##### N4. Compiler errors are swallowed

- `verify_audit.sh` appends compiler output to `output.txt` in the temporary directory. Under `set -e`, a failing `lean` call exits at once, and the EXIT trap deletes `output.txt`.
- The user then sees only "scan: no forbidden tokens …" and exit status 1. I reproduced this with `theorem t_wrong : (1:Nat) = 2 := rfl`.
- `verify_arcs.sh` sends compiler output to `/dev/null`.
- The behaviour is fail-safe, but the failure cannot be diagnosed.

**Fix:** use `lean … >> output.txt || { cat output.txt >&2; exit 1; }`, and the same in `verify_arcs.sh`.

##### N5. The version check and the build can use different toolchains

- `lean --version` is checked in the invocation directory, but compilation happens after `cd "$build"` in `TMPDIR`. Under elan, the toolchain chosen depends on the directory (toolchain files, overrides).
- I demonstrated this with a toolchain file naming 4.33.1 above the temporary directory. The check saw 4.24.0, and the build ran 4.33.1 and failed silently.
- The documented `ELAN_TOOLCHAIN` commands are immune.
- Relatedly, elan does not see `lean/lean-toolchain` from `experiments/009/paper` or from the temporary directory, so that file is documentation only. The paper's wording ("names the same version") is accurate.

**Fix:** export `ELAN_TOOLCHAIN="${ELAN_TOOLCHAIN:-leanprover/lean4:v4.24.0}"` at the top of both scripts (harmless without elan), or run the version check after `cd "$build"`.

##### N6. Table 1 is under-cited in two rows (p. 22)

- **Lemma 3.2 row:** add `switches_nodup` (Audit). Without it, `switch_count` only bounds the number of edges of D_d from above.
- **Counts row:** cite `arcs_complete` and `arcs_nodup` here too, or point to the next row.

##### N7. Two descriptions of counts are imprecise

- **§10.1 (p. 21)** describes `Smoke.lean` as "18 #guard checks of the row tests". In fact:
  - 13 test units and single rows (4 `unitTest`, 3 `termTest`, 6 `graphTest`);
  - 5 check `(arcs k).length`.
- **`verify_audit.sh`'s summary line** says "68 declarations". It should read "68 reports (54 declarations)", since readers will compare it with §10.1.

##### N8. Two §10.2 statements are imprecise (p. 21)

- **"The audit file proves that arcs k lists every Sparse pair once."** The "every pair" half is `arcs_complete`, which is in `Arcs.lean`; only `arcs_nodup` is in the audit file.
- **"With all auxiliary predicates unfolded."** Say what remains:
  - G_k as `Nodes`, `Sparse` and `arcs`;
  - U_S as `Supported S`;
  - Φ_j and Ψ as `solveTerms` and `solveGraph`.

##### N9. Small residues in §10.4, §1.4, Appendix A and Table 1

- **(a)** §2.2 describes admissible sets as unions of cosets of ⟨−1, 2⟩. This is not formalized. It is trivial, but it should be listed with the other §2 facts.
- **(b)** In §10.4, name Propositions 9.1 and 9.2 instead of "the examples in Section 9".
- **(c)** Add one sentence to §10.4 covering the parts that only Table 1's Correspondence column marks as not formalized:
  - the "one in each coordinate" part of Lemma 3.5(ii);
  - Lemma 3.6(i) for general φ;
  - the signs in Lemma 5.4.
- **(d)** In §1.4 (pp. 4–5), the list after "It also records what is not formalized:" is a selection. Adding "notably" avoids reading it as complete.
- **(e)** In Appendix A, "unchanged since commit dc7cc260" is literally true, but the 21 Lean files were last changed in 9ba6a5b; dc7cc260 only touched two notes files in that directory. "As of commit dc7cc260" is unambiguous.
- **(f)** The Table 1 row "heights, nondegeneracy" could read "nondegeneracy: exact; heights: Lemma 2.1(iii) only".

##### N10. Optional

- Add the closed-form edge-set check to `compare_arcs.py`.
- Add `native` to the scan list, so that `decide +native` is caught by the scan as well as by the axiom gate.
- §8 (l. 1398) says the row tests are sound for every L. Cite `term_correct` (CheckTerms) and `graph_correct` (Filters) for this.

#### 8. Correction to my round-1 report

Under Major issue 3, I wrote that `sparse_recovery` is used in the proof of Theorem 1.2(b), and I suggested a label saying so. That was wrong. It is used for part (a): `generic_bound` (Bounds.lean) calls it, and `gap_balance` (Transfer.lean) uses `generic_bound` on the way to `height_through`. The revised Table 1 ("used for (a)") is correct.

#### 9. What I did not check

- **The live GitHub repository.** There was no network access; I saw only the local clone and its remote-tracking branches.
- **An independent kernel replay.** No `leanchecker` exists for 4.24.0, and nothing was downloaded.
- **The code of `graph_checks.py` and `arith_checks.py`**, beyond `corner_edges`. I ran them and they passed.
- **The byte-for-byte Tectonic reproduction of the PDF.**
- **Platforms other than macOS arm64.**
- **The mathematics outside the formal scope.**

I modified nothing in the review package or the repository working copy. One transient output file was written to the system temporary directory during a Python run and deleted in the same command. Everything else was written only to my scratch directory.


## Response to round 2


### Response to the round-2 reports (simulated internal review)

All three round-2 reports recommended minor revision and found no mathematical error. The revised version has 28 pages (previously 26). It builds without warnings in every pass.

Referee A received a review copy for a focused third round. It contained the revised `main.tex` and `main.pdf`, `references.bib`, the round-2 version `main_round2.tex`, and a diff between the two. Referees B and C were not asked for a third round. We checked the changes for their points ourselves, by the runs and negative tests listed at the end.

Bibliography numbers below refer to the revised version: [15] Evertse–Győry (Acta Arith. 1988), [17] Farley–Proskurowski (1984), [18] and [19] Győry–Hajdu–Tijdeman I and II.

#### Global changes

- **Height parameter.** The parameter of ≍ is now T, in §1.2, Lemma 2.1, the palettes Pal(T), T_j and T_G of §8, and QNear T in §10.2. N again means only the number of vertices.
- **Remark 7.5 rewritten.**
  - It now derives the qualitative statement from Theorem 2′ of [15], with a proof in both directions that the condition there is equivalent to rook-rigidity.
  - The paragraph on [19] gives the hypotheses, the equivalence relation, where in the proof the argument sits, and Theorem C.
  - Abstract, §1.5(2), §11.1 and §11.2 now say "follows from [15, Thm. 2′]" instead of "essentially known".
- **Remark 8.1.** The sharp bound 2^{n−2} for S = {2} is now in the text, together with the resulting α, the bound and the list. The k = 4 search is new.
- **Versions of cited papers.** A note at the start of §11, referred to from the Organization paragraph, says which versions of [2], [8], [18] and [19] we read.
- **Brešar.** The disclaimer now appears once, in §11.3.
- **Scripts.**
  - `verify_audit.sh` and `verify_arcs.sh` were revised.
  - `graph_checks.py` now checks the two-terminal series-parallel property of G_k.
  - `compare_arcs.py` now also compares against a closed form.
  - `checks/k4_search.py` is new.

#### Referee A

- **M5 (notation).** Done (see Global changes).
- **A1 (attributions to [18] and [19]).**
  - **Versions read.**
    - [18]: arXiv:1408.5873v1.
    - [19]: an author's version dated 24 April 2016.
    - [15]: the published version.
    - [2]: the arXiv version.
    - [8]: arXiv:1409.2218v1.

    §11 now states this for the preprints. We did not compare them with the published versions, and the paper says so.
  - **§11.1.**
    - The finiteness results for graphs held together by triangles are now attributed to [18, §5], Theorems 5.1–5.5 there.
    - Their effective versions over number fields are attributed to [19, §7], "Effective results for △-connected graphs", Theorems 7.1 and 7.2 there.
    - The vague phrase about auxiliary graphs is gone.
  - **[19, Thm. 5.1], checked in the author's version.**
    - *Hypothesis.* The graph is doubly connected and has at least one edge. "Doubly connected" is defined in §4 there: the graph stays connected after deleting any edge. Remark 7.5 now says this. It also notes that a connected rook-rigid graph with at least three vertices is doubly connected, because a bridge is a matching cut.
    - *Counting.* "Infinitely representable" counts representations up to S-equivalence, A′ = εA + β with ε ∈ O_S^* and β ∈ O_S (§2 there). Remark 7.5 states this and notes that it gives the same classes as our maps x ↦ ux + a.
  - **Where non-induced representations enter.**
    - The proof of a) ⇒ c) is in §10 there. It attaches the cycle system (9) and states that its solutions correspond to the arrow values of representations of graphs with the same vertices and edges and possibly further edges.
    - Remark 7.5 uses only the inclusion we need: the edge differences of every realization solve the system.
    - The remark also says that the degenerate solution has to come from one of the infinitely many realizations, since all but finitely many classes are degenerate. This is how the argument in [19] proceeds, and it is what makes the integrated map injective. We noticed this point while checking the source.
  - **Theorem C.** In [19], Theorem C is derived from Theorem 2 of a 1988 paper of Evertse and Győry in Compositio Mathematica, which is not our [15]. The paper cites Theorem C as [19, Thm. C] only.
- **B1.** Done:
  - "relabelling the values … injectively by integers in {0, …, N−1}";
  - 2^m ≥ N;
  - an explicit sentence saying why N ≥ 3 and 2 ∈ S.
- **B2.** Done. The sentence before Prop 7.4 now names the two properties of G_k that are used: rook-rigidity, and that the route cycles, of length exactly k, determine potentials (Lemma 3.6(ii)). It names splitting as a property of U.
- **B3.** Done.
  - The proof uses σ_m = Σ_{i≤m} 2^{e_i−e_1}. It gives 2^{e_{m+1}−e_1} ≤ σ_m, so σ_{m+1} ≤ 2σ_m, and hence 2^{e_n−e_1} ≤ 2^{n−2}.
  - For n ≥ 3 the bound is sharp, by (1, 1, 2, …, 2^{n−3}, −2^{n−2}).
  - The wording is now "α = 2^{k−2} can be taken", and the bound is (2^{k−1})^{M−1} by Remark 7.2.
  - The list for Corollary 1.4(b) is all nondegenerate zero sums (±2^{f_1}, …, ±2^{f_k}) with |f_i| ≤ k−2. It contains a normalization of every nondegenerate zero sum of length k.
- **B4.** Done: bounds for every admissible set, complete lists for U_S with 2 ∈ S.
- **B5.** Done, in stronger form. Item (2) now reads "an explicit, quantitative form of the principle …". It says that the qualitative form follows from [15, Thm. 2′] and is implicit in the proof of [19, Thm. 5.1].
- **B6.**
  - CHKT: "of length n ≥ 3" was added.
  - Ruzsa: we checked that Theorem 3.1 of Ruzsa's paper is the statement for the graph on ℚ, including bipartiteness for 2 ∉ S. No change.
- **B7.** Done. §11.4 says that for k = 4 the bound is Vojta's, as reported in [2].
- **B8.** Done. Former Q12.3 is now Q12.3 (induced realizations) and Q12.4 (number fields).
- **B9.** Done. The rook embedding is relabelled in ℚ and translated so that π(o) = (0, 0). The conditions of [15] are stated in words.
- **B10.** We checked Theorem 1 of [2] in the arXiv version. S is a finite set of places of K that contains all infinite places and has at most three elements. The current wording matches this, so no change.
- **C1.** Done. Q12.1 now records the necessary condition: such a graph is rook-rigid, so it has at least 3(|V(G)| − 1)/2 edges, and G_k attains this.
- **C2.** Done.
  - A complete search covers all exponents permitted by Theorem 1.2(b), (4α)^M = 16^6 = 2^24, in `checks/k4_search.py`.
  - The largest height of a ratio of edge differences of U_{2}-realizations of G_4 ≅ K_{2,3} is 4, against the proved bound 8^5. An example is in Remark 8.1.
  - A brute-force check over integer values in [−70, 70] gave the same maximum. It is not part of the repository.
- **C3.** Adopted, with the complete argument in Remark 7.5 (see Global changes).
- **C4.** Done: "(S for subgraph)".
- **C5.** Done. §11.4 says that for S = {2}, Prop 7.4(a) alone bounds the realizations, and that what is specific to G_k is direction (a).
- **Minor point 18** (merged question). See B8.

#### Referee B

- **N1.** Done; the bookmark reads D_d.
- **N2.** Done.
  - The bound is due to Farley and Proskurowski, Congr. Numer. 41 (1984) 153–165 (Zbl 0546.05037). It is now [17].
  - Bonsma, Farley and Proskurowski gave another proof and characterized the extremal graphs, proving a conjecture of Farley and Proskurowski.
  - We checked this against the zbMATH reviews and the BFP text. We did not see [17] itself.
- **N3.** Done, with neutral wording. KLP state Cor. 2 for connected graphs and derive it from their Thm 1, which assumes at least three vertices. We do not assume connectivity, and K_2 shows that the three-vertex hypothesis cannot be dropped.
- **N4.** Done ("Conversely, a graph without a matching cut that attains the bound need not be rook-rigid").
- **N5.** Done.
  - `graph_checks.py` asserts the two-terminal series-parallel property of G_k, with terminals o and ℓ, for 3 ≤ k ≤ 16.
  - It also asserts two negative controls: K_4, and the Wheatstone bridge.
  - §10.4 and Appendix A describe the check precisely. The rerun passed.
- **N6.** (a), (b) and (c) done. For (b), Prop 3.7(iv) now states the route facts, and the proof of Prop 4.7 refers to them.
- **N7.** We compared Remark 4.3 with KLP's text. "Nontrivial" means that both projections have at least two vertices, and KLP renamed the quasiprimeness of Lamprey and Barnes as S-primeness. The paraphrase is accurate. We added KLP's plotting formulation.
- **N8.** Done. The disclaimer is now only in §11.3.
- **N9.**
  - §11.3 describes [Bresar2000] as announcing a characterization of the S-prime graphs of connectivity 2, and notes the 2004 paper with the same title.
  - It says that the S-primeness, and possibly the minimality, of G_k might be derivable from that work, and that we have not been able to consult it.
  - We did not verify the catalogue description you saw, and we do not use it.
  - Status of the 2004 paper: Crossref and OpenAlex list it as freely available in Elsevier's open archive, but the publisher's site refused access from our environment. It remains unread, and we agree that it must be read before submission (your §5).
- **N10.** Done ("place the vertices injectively in the plane so that adjacent vertices share a row or a column").
- **N11.** Done. Prop 3.7(iv) states that bottom–top paths of D_d are routes and that the cycles of G_k through the closing edge are exactly the route cycles. The proof notes the non-route k-cycles in arm A for even k.
- **N12.** Done (see A C1).
- **N13.** Done (Figure 2 caption).

#### Referee C

- **N1.**
  - `experiments/009/paper/` is committed with this revision. `paper/SHA256SUMS` lists every file in it, including `Audit.lean`, `ArcsDump.lean`, the scripts, the sources and the PDF.
  - Appendix A says "as of commit dc7cc260" and points to `paper/SHA256SUMS`.
- **N2.** Done. The bullet now says: "if S is a list of primes, Supported S consists of the nonzero rationals whose reduced numerator and denominator are products of elements of S, that is, it is U_S". The inductive definition is described in the list of definitions just above it.
- **N3.** Done (`python3 -I -B`; no `__pycache__` appears).
- **N4.** Done. Compiler output is printed and the script exits with status 1. A negative test with a type error shows Lean's message.
- **N5.** Done. The version check now runs in the build directory. Negative test: with a `lean-toolchain` naming 4.33.1 in the temporary directory, both scripts refuse with "this script needs Lean 4.24.0".
- **N6.** Done.
  - `switches_nodup` (Audit) was added to the Lemma 3.2 row.
  - The counts row says "the edge count together with the next row".
  - The edges row cites `arcs_complete` and `arcs_nodup`.
- **N7.** Done.
  - Smoke: 13 checks of the unit, term and graph tests, and 5 of the lengths of `arcs k`.
  - Summary line: "axioms: 68 reports for 54 declarations; 4 declarations without axioms, …".
- **N8.** Done.
  - "`arcs_complete` (Arcs) and `arcs_nodup` (Audit)".
  - The text says what remains folded: G_k as `Nodes`/`Sparse`/`arcs`, U_S as `Supported S`, and Φ_j and Ψ as `solveTerms` and `solveGraph`.
- **N9.**
  - (a) Cosets of ⟨−1, 2⟩: done.
  - (b) Props 9.1 and 9.2 are named: done.
  - (c) A new §10.4 item covers Lemma 3.5(ii) "one in each coordinate", Lemma 3.6(i) for general φ, and the signs in Lemma 5.4. Lemma 3.5(iii) was already listed.
  - (d) "notably": done.
  - (e) "as of commit dc7cc260": done.
  - (f) Table 1 row: done.
- **N10.** Done.
  - The closed-form check is in `compare_arcs.py`.
  - `native` is in the scan list. Negative test: `decide +native` gives "forbidden token found".
  - §8 cites `term_correct` (CheckTerms) and `graph_correct` (Filters) for soundness.
- **§8 of the report (correction).** Noted; Table 1 was already correct.

#### Runs and negative tests for this revision (2026-12-12, macOS arm64)

Runs:
- `verify_audit.sh`: exit 0, about 10 s. Scan clean, 22 files compiled, 68 reports for 54 declarations.
- `verify_arcs.sh`: exit 0, about 10 s. For 3 ≤ k ≤ 10 the formal edge lists agree with the recursive description, in order and orientation, and their edge sets agree with the closed form.
- `graph_checks.py 7`: exit 0, 33.78 s.
- `k4_search.py`: exit 0, under 0.1 s.

Negative tests:
- `compare_arcs.py` with two edges swapped, one edge reversed, or one edge replaced by a duplicate: exit 1 in each case.
- `verify_audit.sh`:
  - with `sorry` or `decide +native` added: "forbidden token found", exit 1;
  - with a type error: Lean's message, exit 1;
  - with a foreign toolchain: refused, exit 1.


## Round 3 (focused check by referee A)


### Referee report A, round 3 (focused check)

This is a simulated internal report, not an external review.

**What I used:**
- the revised draft (28 pp.) and the diff against the round-2 version;
- the provided texts of Evertse–Győry, Acta Arith. 50 (EG88);
- Győry–Hajdu–Tijdeman II, author's version of 24 April 2016 (GHT II);
- GHT I, arXiv v1;
- Bajpai–Bennett, arXiv version (BB);
- Klavžar–Lipovec–Petkovšek 2002 (KLP);
- `k4_search.py`, which I ran, plus my own re-implementation of the k = 4 search.

#### 1. Remark 7.5

**(a) Translation into EG88 Thm 2′: verified.**
- **Variables and forms.** With X_o = 0 there are m = N−1 ≥ 2 variables, and F has degree M ≥ 2. Distinct edges give non-proportional forms, so 𝓛₀ is a maximal set of pairwise independent factors. With one form per pair, 𝓛 is pairwise independent. K = G = Q.
- **Ring.** R = Z[1/∏p] has R^× = U_S. A realization with f(o) = 0 takes values in R, since its values are sums of S-units along paths. Conversely, if F(x) ∈ R^× and every factor lies in R, then every edge difference lies in R^×. Injectivity holds exactly when no form of 𝓛 vanishes.
- **Proportionality.** If f′ = uf + a and f(o) = f′(o) = 0, then a = 0. If x′ = λx, then λ is a quotient of two S-units, so λ ∈ U_S.
- **Optional additions (one clause each):**
  - why λ ∈ U_S;
  - every finitely generated subring of Q lies in some Z[1/n], so "for every R" and "for every S" agree;
  - 𝓛 ⊇ 𝓛₀, by keeping the orientation used in 𝓛₀ for edge pairs.
- **Cosmetic.** p denotes both vertices and primes in the same sentence (also in §11.2).

**(b) Wording of Thm 2′: verified.** It matches EG88 §2 on four points:
- the definitions of 𝓛-admissible and 𝓛₀-(non)degenerate subspaces;
- the standing hypotheses: m ≥ 2, degree ≥ 2, 𝓛₀ a maximal pairwise independent set of factors, 𝓛 ⊇ 𝓛₀ pairwise independent;
- the equivalence (2′.1) ⇔ (2′.2);
- (2′.2) counts finitely many pairwise linearly independent solutions over every finitely generated R.

Optional: write "subspace V of Q^{N−1}".

**(c) Equivalence with rook-rigidity: verified; both directions are complete.**
- **Non-collinear rook embedding ⇒ the condition fails.**
  - After relabelling, π(o) = (0,0).
  - V is two-dimensional: a horizontal edge forces s = 0 and a vertical edge forces t = 0.
  - V is 𝓛-admissible by injectivity.
  - Each edge form restricts to a multiple of s or of t, so among any three edge forms two are proportional on V. Hence V is 𝓛₀-degenerate.
- **The condition fails ⇒ non-collinear rook embedding.**
  - The representatives are restrictions of forms of 𝓛₀, so a linear dependence among them would make V 𝓛₀-nondegenerate. They are therefore independent.
  - The coefficients are unique, and r = dim V ≥ 2.
  - Injectivity follows from 𝓛-admissibility, with c(o) = 0.
  - Each edge moves exactly one coordinate, and every class is carried by some edge.
  - The target Q × Q^{r−1} is allowed, since rook embeddings go into arbitrary X × Y.

**(d) GHT paragraph: verified, except for two fixes.**

Verified:
- "Doubly connected" (GHT II §4): at least one edge, and still connected after deleting any edge. This is the same as connected and bridgeless.
- Thm 5.1 (§5) concerns induced representations.
- The proof of a)⇒c) in §10 attaches one equation of type (9) per cycle, with coefficients in {−1, 0, 1}, uses Thm C, and allows additional edges.
- The paper's bridge/matching-cut step and its integration step are correct.

**Fix 1 (needed): the attribution of Theorem C.**
- GHT II do not claim Thm C as their own. In §9 they state it as a consequence of Theorem 2 of Evertse–Győry, Compositio Math. 66 (1988), their ref. [6] on weighted unit equations. They describe it as generalizing work of Evertse and of van der Poorten–Schlickewei, and their proof reduces to that theorem.
- That is a different paper from the Acta Arith. one cited as EvertseGyory1988.
- As written, "a finiteness theorem … [GHT2016, Thm. C]" reads as GHT's own result.
- Proposed wording: "…a finiteness theorem for its nondegenerate solutions, which they state as Theorem C and derive from a theorem of Evertse and Győry on weighted unit equations [GHT2016, §9]".
- If the Compositio paper is cited directly, add it as a separate bibliography entry, and say only what GHT say about it unless it has been read.

**Fix 2 (minor; the looseness comes from GHT's own word "bijection" in §10).**
- A solution of the cycle system need not integrate to an injective map. For C₄, the arrow values 1, 1, −1, −1 give the vertex values 0, 1, 2, 1.
- So only solutions with distinct vertex values correspond to representations with additional edges.
- Proposed wording: "every realization in our sense gives a solution, and realizations differing by x ↦ ux + a give proportional solutions"; and "a degenerate solution coming from a realization gives…". Injectivity of (g, f−g) needs f to be injective.
- The argument only uses this direction, so nothing else changes.

#### 2. Remark 8.1: verified

- **The bound.**
  - s_m ≠ 0 by nondegeneracy, and s_m ∈ 2^{e_{m+1}}Z.
  - |s_m| ≤ 2^{e₁}σ_m, so σ_{m+1} ≤ 2σ_m.
  - Hence 2^{e_n−e₁} ≤ σ_{n−1} ≤ 2^{n−2}.
- **Sharpness.** (1, 1, 2, …, 2^{n−3}, −2^{n−2}) has n terms and sums to 0. It is nondegenerate: a vanishing subsum must contain the negative term, and then all the positive terms. This agrees with my round-2 search for n ≤ 8.
- **Constants.** α = 2^{k−2} holds, and Remark 7.2 gives (2^{k−1})^{M−1}.
  - Optional: Prop 7.4(a) with c = k gives (2^{k−2})^{M−1} directly, since 2^{n−2} ≤ 2^{k−2} for every length n ≤ k. For k = 4 that is 4⁵ instead of 8⁵.
- **The list for Cor 1.4(b).** Normalizing by any term gives exponents in [−(k−2), k−2], so every normalization of every nondegenerate zero sum is in the list.
- **The k = 4 claim.**
  - N = 5 and M = 6, so 8⁵ is right.
  - The example (0 at o and −3 at ℓ; −4, −2, −1 at the other three vertices) has differences −4, −2, −1 and −1, 1, 2. It is injective, with height 4.
- **The script.** It runs in about 0.02 s and reports 10 normalized realizations, maximum height 2² = 4, and the paper's example.
- **Coverage of the script's range.**
  - Thm 1.2(b) with α = 4 and M = 6 gives (4α)^M = 2²⁴.
  - Translate so that f(o) = 0, and multiply by ±2^t so that the smallest of the six exponents is 0. Every realization then has all exponents in [0, 24].
  - The script enumerates:
    - both signs;
    - all exponents in [0, 24] for both edges at each vertex of the 3-part;
    - every value of f(ℓ) ≠ 0 that arises;
    - all 3-subsets.
  - For fixed f(ℓ) and x the exponent pair is unique, so the dictionary loses nothing.
  - So the search is complete for the range of Thm 1.2(b), and a fortiori for the 2¹⁵ of Remark 7.2.
- **Independent re-implementation.** I normalized one o–m edge to 1 and took exponents in [−24, 24]. The maximum height is again 4, with 15 classes, the same count as my round-2 search with |e| ≤ 8.

#### 3. Wording items

- **Prop 7.4(b): verified.**
  - Relabelling into {0, …, N−1} preserves injectivity and the edge types.
  - 2^m ≥ N gives N−1 < 2^m.
  - N ≥ 3 because connected graphs on at most two vertices are rook-rigid. So 2 ∈ S, and all differences are S-units.
- **Paragraph before Prop 7.4: verified.** It now names exactly what the proof of (b) uses.
- **§1.5: verified.**
  - (1) separates bounds (every admissible U) from lists (U_S with 2 ∈ S).
  - (2) is backed by Remark 7.5.
  - Nit: "is known" here, but "known in substance" in Remark 7.5. Suggest "Its qualitative form follows from…".
- **Version note in §11: verified** against GHT II (dated 24 April 2016), GHT I v1 and BB. I could not check CHKT.
- **§11.1: verified.**
  - GHT I: Thm 2.1, Thm 6.1, §5 (triangle graph, Thms 5.1–5.4), and the §3 definition of a nondegenerate cycle.
  - GHT II: §7 (effective versions over number fields).
  - A1 is resolved.
- **§11.2: verified** against EG88 §4: F = X₁⋯X_m(X₁+⋯+X_m) with 𝓛 the subset sums. The substitution checks.
  - Nit: contiguous subsums are of the form Y_j − Y_i, so write "conditions not all of which are of the form Y_i ≠ Y_j".
- **§11.3: verified against KLP.** All of these are accurate:
  - Thm 1 (connected, at least three vertices);
  - Cor 2 (connected; from Lamprey–Barnes 1981, which is KLP ref. 7);
  - Cor 5;
  - §2 (plottings; a cut vertex makes a graph S-composite);
  - §3 (K₃ and K₂,₃ are the only basic S-prime graphs with at most six vertices; A_n has 2n−1 vertices and 3n−3 edges, A₃ = K₂,₃; Thm 6).
- **§11.4: verified** against BB Thm 1.
  - Thm 1: S is a set of places containing the infinite ones, with |S| ≤ 3; the equation has five terms. BB's degeneracy (a two-term vanishing subsum) is equivalent, for five terms, to having any vanishing proper subsum.
  - BB's introduction credits Vojta's thesis for four terms.
- **Q12.1: verified.** Let G be connected with at least three vertices and not rook-rigid. Take S to be the primes below |V| (so 2 ∈ S).
  - Prop 7.4(b) gives unbounded realizations, while the finiteness theorem gives a finite α, so conclusion (b) fails.
  - Rook-rigid implies no matching cut, hence at least ⌈3(n−1)/2⌉ edges, and G_k attains this.
- **Abstract: verified.** It matches Thm 1.2, and the Evertse–Győry sentence is justified by Remark 7.5.

#### 4. Round-2 points

- **Resolved:** A1, B1–B5, B7–B10, C1–C5, and the ≍ letter.
- **B6, partly open.** The CHKT part (n ≥ 3) is fixed. The Ruzsa part is unchanged: §9.3 still cites Ruzsa Thm 3.1 for the graph on Q.
  - I have no Ruzsa text. GHT I §3 reports Ruzsa's parity result for the graph on the S-integers.
  - Either confirm that Thm 3.1 is stated over Q, or write "for the graph on Z_S [Ruzsa, Thm 3.1]; the same parity argument works on Q". The paper proves the statement anyway.

#### Overall recommendation

All revised mathematics is correct.
- Remark 7.5 is faithful to EG88 Thm 2′, and its equivalence proof is complete.
- Remark 8.1 is correct, and the k = 4 search is correct and complete for the range of Thm 1.2(b).

Remaining:
- the Theorem C attribution (needed, one sentence);
- the solution/realization precision in Remark 7.5 (minor);
- the Ruzsa citation (minor, carried over);
- optional nits.

**Recommendation: accept after these minor wording fixes.** No further round is needed in my area once the Theorem C sentence is corrected.


## Changes after round 3


### Changes after round 3

Referee A's focused third report found all revised mathematics correct. It recommended acceptance after minor wording fixes, and said that no further round was needed in that area once the Theorem C sentence was corrected. The final draft was changed as follows. These changes were checked by the author instance against the same source texts, but not by a further simulated round. Statement numbers refer to the final `main.pdf`.

#### Needed

**Attribution of Theorem C (Remark 7.5).**
- Before: the citation [GHT2016, Thm. C] read as if the finiteness theorem were due to Győry, Hajdu and Tijdeman.
- Now: Remark 7.5 says that they state it as Theorem C and derive it from a theorem of Evertse and Győry on weighted unit equations [GHT2016, §9].
- Checked against the author's version of GHT II:
  - §9 states Theorem C as a consequence of Theorem 2 of their reference [6], Evertse–Győry, Compositio Math. 66 (1988);
  - §9 announces that Theorem C is used in §10.
- The Compositio paper is not cited directly, because it was not read. It is a different paper from the Acta Arithmetica paper [15]. The proof audit and the novelty assessment already recorded this distinction; only the manuscript was imprecise.

#### Minor

**Solutions versus realizations (Remark 7.5).** The paragraph now states only the direction that is used:
- the edge differences of every realization form a solution of the cycle system;
- inequivalent realizations give non-proportional solutions, since the graph is connected;
- the degenerate solution is taken from a realization f. The text says why (g, f − g) is a rook embedding that is not collinear: it is injective because f is, and the set R of edges is nonempty and proper.

The round-3 review copy predates a correction already made in the draft: the degenerate solution was taken from a realization. That correction covered part of this point, and the final text adds the rest. The C₄ example in the report (arrow values 1, 1, −1, −1 integrate to 0, 1, 2, 1) shows why the restriction is needed.

**Ruzsa citation (§9.3; point B6 of round 2).** No change. The local text of Ruzsa 2011 (Publ. Math. Debrecen 79, DOI 10.5486/PMD.2011.5135), §3, states Theorem 3.1 for the graph on ℚ whose edges join rationals with an S-unit difference. For 2 ∉ S it adds that only even cycles occur, because this graph is bipartite. So the citation for the graph on ℚ is accurate as it stands.

#### Optional points, all adopted

**Translation into Evertse–Győry, Thm 2′ (Remark 7.5).**
- 𝓛 ⊇ 𝓛₀: the forms of 𝓛 are oriented as in 𝓛₀ for the edges.
- The ring is now called ℤ_S, the rationals whose denominators have no prime factor outside S. Its unit group is U_S. Every finitely generated subring of ℚ has this form, so "for every finitely generated R" and "for every S" agree.
- Proportional realizations with f(o) = 0 differ by a factor in U_S, since the factor is a quotient of two S-units.
- V is a subspace of ℚ^{N−1}.

**Notation clash.** The letter p denoted both vertices and primes in one sentence of Remark 7.5 and of §11.2. Both places now use ℤ_S.

**Remark 8.1.**
- The bound 2^{n−2} holds for every length n ≤ k. So Proposition 7.4(a) with c = k gives (2^{k−2})^{M−1}, using that G_k is rook-rigid (Theorem 4.2) and has cycles of length at most k (Proposition 3.7(iv)).
- For k = 4 this is 4⁵, instead of the 8⁵ obtained before through Remark 7.2.
- The search range of `checks/k4_search.py` is unchanged: exponents 0 to 24, from Theorem 1.2(b). It covers both bounds.

**Wording.**
- §1.5 now says "Its qualitative form follows from …", and Remark 7.5 says "This qualitative statement follows from two earlier results".
- §11.2 now says "conditions not all of which are of the form Y_i ≠ Y_j", since the contiguous subsums do have that form.

#### Layout

The longer Remark 7.5 moved a page break, which left page 23 underfull. Table 1 was moved in the source to the start of Section 10. It is now set at the top of the page on which Section 10 begins. The build again has no warnings, no overfull or underfull boxes, and 28 pages.

#### After round 3: Brešar 2004

The paper of Brešar on S-prime graphs of connectivity 2 (Discrete Math. 282 (2004) 43–52) was novelty risk 1 of the submission assessment, because it could not be consulted before. It was read in full after round 3, in the publisher's open-archive version; the text is not published here. No simulated referee has reviewed the resulting changes.

**What the paper contains.**
- Definition 1: (weakly) u,v-critical graphs, defined through the path colourings of Klavžar, Lipovec and Petkovšek; the basic versions are defined after Proposition 2.3.
- Propositions 2.3 and 2.4: identifying graphs of these classes at two vertices. Two basic weakly u,v-critical graphs give a basic u,v-critical graph, and three give a basic S-prime graph. For the first of these the proof is indicated as similar to that of Proposition 2.3.
- Theorem 3.1: a characterization of the basic S-prime graphs of connectivity 2 with a cutset of two nonadjacent vertices.
- Theorem 4.1: a pendant edge turns a basic u,v-critical graph into a basic weakly critical one, and conversely.
- §4: basic S-prime graphs of arbitrarily large diameter. §5: simple S-prime graphs and extensions (Theorem 5.2).
- The graphs G_k, route cycles and edge counts do not occur.

**Consequence.** Induction over the arms gives that D_d is basic s,t-critical for d ≥ 2, starting from C_4 = two paths of length 2. Then G_k, for k ≥ 4, is the identification at o and ℓ of three basic weakly o,ℓ-critical graphs: the two halves of arm A, and arm B with the closing edge. So G_k is basic S-prime by Brešar's Proposition 2.4. Theorem 4.2 and the basic S-primeness in Proposition 4.7 are therefore not new for k ≥ 4. Every basic S-prime graph built from paths of length 2 with these operations has 3(n−1)/2 edges.

**Changes.**
- New Remark 4.8 gives this derivation with precise citations. It says that the proof of Proposition 2.4(ii) is only indicated in Brešar's paper, that our proofs are independent of his results, that Theorem 4.2 is formalized, and that Proposition 4.7 also bounds the edges of proper subgraphs.
- §1.5 (contribution (2) and the paragraph on known ingredients) and §11.3 now state this. §11.3 summarizes Brešar's results and no longer says that the paper could not be consulted.
- `novelty_assessment.md`: claims 2 and 3 are now *Standard*; the Brešar row and §5 item 3 are updated. `submission_assessment.md`: risk 1 is settled against the graph-theoretic part, and the readiness row is done. `proof_audit.md`: Remark 4.8 is audited, with the edge count (finding 19).
- The manuscript has 29 pages. To avoid an underfull page, pages may now end at different heights (`\raggedbottom`). The build has no warnings and no overfull or underfull boxes.
