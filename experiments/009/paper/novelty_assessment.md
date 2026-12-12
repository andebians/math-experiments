# Novelty assessment for the manuscript

This is an internal assessment, written on 2026-12-12 while preparing `main.tex` and revised after three rounds of simulated internal referee reports (the third a focused check by referee A). After the third round, Brešar 2004 was read in full (claims 2 and 3, §5 item 3).

It re-examines the earlier novelty check of experiment 009 (`../checkpoint-2026-12-11/009_novelty.md` and `009_prior.md`) and classifies every claim of the manuscript.

It is not an expert opinion. Before any priority claim is made in public, specialists should check §1 and §5 below. The relevant fields are decomposable form equations, difference graphs of S-units, and S-prime graphs.

Statement numbers refer to the compiled manuscript `main.pdf`.

## 1. Claim by claim

Categories:
- *Established*: proved in the literature, and cited.
- *Standard*: a short consequence of known results, or a routine argument.
- *Essentially known*: the qualitative content is in or implicit in the literature; the manuscript adds explicit constants or a different formulation.
- *New combination*: known ingredients, combined in a way we did not find in the literature.
- *Potentially original*: we found no earlier statement, but the search (§3, §5) is not exhaustive.

| # | Claim (manuscript) | Category | Closest prior work and comment |
|---|---|---|---|
| 1 | G_3, G_4 and G_5 are S-prime, even basic S-prime | Established | G_3 = K_3. G_4 ≅ K_{2,3} ≅ A_3. G_5 ≅ A_4, where A_n is the family of Klavžar–Lipovec–Petkovšek (KLP 2002, Thm 6; basic S-prime). KLP §3: K_3 and K_{2,3} are the only basic S-prime graphs on at most six vertices (read in the full text). The isomorphism A_4 ≅ G_5 is given explicitly in Remark 4.6 and was checked edge by edge. |
| 2 | G_k is rook-rigid (= S-prime) for every k ≥ 3 (Thm 4.2) | Standard | For k ≥ 4 it follows from Brešar 2004 (Thm 4.1 and Prop 2.4) by a short induction over the arms, which the manuscript gives in Remark 4.8; G_k does not occur in Brešar's paper. G_3 = K_3. Our proof is direct and formalized. For k ≥ 6, G_k is not of the form A_n (degree argument, Remark 4.6). |
| 3 | G_k is basic S-prime: no proper subgraph on ≥ 3 vertices is S-prime (Prop 4.7) | Standard | The derivation from Brešar 2004 in Remark 4.8 gives basic S-primeness directly. Our proof was suggested by simulated referee B and written out and checked by us. It uses the edge bound of Farley–Proskurowski together with Lemma 4.4, and it also shows \|E(H)\| ≤ 3\|V(H)\|/2 − 2 for every proper subgraph H with an edge, which Brešar does not discuss. |
| 4 | A rook-rigid graph with ≥ 3 vertices has no matching cut (Lemma 4.4) | Established | Lamprey–Barnes, as reported in KLP 2002, Cor. 2 (stated there for connected graphs, derived from their Thm 1, which assumes at least three vertices). Our proof is self-contained and does not assume connectivity. K_2 shows that the hypothesis of at least three vertices is needed. |
| 5 | M(k) = 3(N−1)/2 is the minimum number of edges for graphs without a matching cut, hence for S-prime graphs on ≥ 3 vertices; G_k attains it (Remark 4.6) | Established | The bound and its sharpness: Farley–Proskurowski (1984), zbMATH review checked; Bonsma's EuroComb 2005 note, read in full, says the same. Another proof, and the characterization of the extremal graphs conjectured by Farley–Proskurowski: Bonsma–Farley–Proskurowski (2012), abstract checked. The first draft attributed the proof of the bound to the 2012 paper; this was corrected during the final check. The extremal graphs need not be S-prime (bowtie; KLP §2). |
| 6 | G_k is 2-connected and two-terminal series-parallel, has tree-width ≤ 2 and no K_4 minor; it is bipartite iff k is even; its cycles have length ≤ k (Prop 3.7) | Standard | Routine consequences of the recursive description. Duffin (1965) is cited for background. |
| 7 | Dyadic splitting (Def 5.1) | Established | Ruzsa (2011), proof of Thm 3.3, pp. 679–680: the identity 1 = 1/2 + … + 1/2^{k−1} + 1/2^{k−1}, and the replacement of a term u by u/2, u/4, … (read in the full text). |
| 8 | Splitting preserves nondegeneracy and distinct tail subset sums, via the 2-adic valuation (Lemma 5.2) | Standard, new use | A short valuation argument. We did not find it stated in this form. |
| 9 | A bound for length k gives the bound 2α for all lengths 2 ≤ j ≤ k (Remark 5.3) | Standard | A direct consequence of Lemma 5.2(a), pointed out by simulated referee A. No graph is involved, and the manuscript says so. |
| 10 | Placement into the two arms (Lemma 5.4) | Standard | Elementary once G_k is defined. |
| 11 | Thm 1.2(a): a bound β for realizations of G_k gives the bound (4^{j+1}β)^j for nondegenerate zero sums of every length 2 ≤ j ≤ k, for every admissible U | Potentially original (new combination) | We found no earlier statement. The main new step is the collision recursion (Lemma 6.1) on degenerate auxiliary sums. For U_S the qualitative content follows from the finiteness theorem; what is new is the explicit transfer, and its validity for every admissible U. |
| 12 | Thm 1.2(b): a bound α for nondegenerate zero sums of length exactly k gives the bound (4α)^M for realizations of G_k | Known qualitatively; new in explicit form | Prop 7.4(a) shows that (b) is a case of an elementary principle for rook-rigid graphs. Its qualitative form for U_S follows from Evertse–Győry 1988, Thm 2′: Remark 7.5 gives the translation and proves that condition (2′.1) is equivalent to rook-rigidity (suggested by simulated referee A in round 2, re-derived by us). The implication rook-rigid ⇒ finite is also implicit in the proof of Győry–Hajdu–Tijdeman 2016, Thm 5.1 (§10 there). Not in those papers: the explicit constant, the validity for every admissible U, and the restriction to length exactly k, which uses splitting (Remark 5.3) and the route cycles of length k (Lemma 3.6(ii)). |
| 13 | Prop 7.4(b): a connected graph that is not rook-rigid has U_S-realizations with unbounded ratios once S contains all primes < N | Standard | An elementary construction, f_m = π_1 + 2^m π_2. GHT 2016 contains the analogous direction for their representations. |
| 14 | Remark 7.5: for every finite S, a connected graph has finitely many U_S-realizations up to affine maps iff it is rook-rigid | Established | Follows from Evertse–Győry 1988, Thm 2′, once its condition is identified with rook-rigidity; the manuscript gives this identification (both directions) and says that the statement is known in substance. One direction is implicit in the proof of GHT 2016, Thm 5.1. Not claimed as new. |
| 15 | Cor 1.4: exact conversion of complete lists in both directions | Standard consequence of 11 and 12 | Palette enumeration plus filters. The formalization is new. The manuscript says that the procedures are not practical. |
| 16 | Remark 8.1: for S = {2}, nondegenerate zero sums of length n have ratios of height ≤ 2^{n−2}, sharp for n ≥ 3; hence α = 2^{k−2} and, by Prop 7.4(a), the explicit graph bound (2^{k−2})^{M−1}; for k = 4 the true maximum is 4 (computer search) | Standard | An elementary 2-adic argument, suggested by simulated referee A (round 1: (n−1)!; round 2: the sharp form). Probably folklore; the manuscript does not claim it as new. The k = 4 search is a script, not a proof. |
| 17 | Prop 9.1: G_3, and K_{2,3} with 4-term sums | Standard | Elementary. Probably known implicitly. |
| 18 | Prop 9.2: cycles of length ≥ 4 fail | Established (C_4) / Standard | The C_4 example 0, 1, 1+t, t is Ruzsa's (2011, p. 678), and the manuscript cites it. The family for longer cycles and the non-rook-rigidity of C_k are elementary. |
| 19 | §9.3: for 2 ∉ S, graphs with U_S-realizations are bipartite, so G_k has none for odd k | Established | Ruzsa (2011), Thm 3.1, p. 678. For S = {p}: Ćustić–Hajdu–Kreso–Tijdeman (2015), Thm 1.2. Both are cited. |
| 20 | Lean 4 formalization of the transfer, the list conversion, rook-rigidity of G_k and the corner lemma | New | We know of no earlier formalization of these statements. Its significance is methodological. |

**Strongest defensible claim.**

> For every k ≥ 3 there is an explicit graph G_k, independent of S, with N < 2^{k/2+1} vertices and the minimal number 3(N−1)/2 of edges for an S-prime graph. For every admissible U (in particular U_S with 2 ∈ S), height bounds for U-realizations of G_k and height bounds for nondegenerate zero sums of length k in U determine each other, with explicit constants and an explicit (but impractical) conversion of complete lists. By dyadic splitting, the same bounds also control all shorter lengths. G_k is rook-rigid (S-prime), and even basic S-prime. The transfer, the list conversion and the rook-rigidity of G_k are machine-checked in Lean 4.

We found no earlier statement of this. The manuscript states it in this form (abstract, §1.5) and makes no claim of a new finiteness or effectivity result.

## 2. Cycles: why injectivity is not nondegeneracy

Let f be an injective realization of the cycle C_k with consecutive differences δ_1, …, δ_k.

- **Injectivity.** f(p) = f(q) for two distinct vertices means that the differences along one of the two arcs from p to q sum to zero. So injectivity says exactly that no proper nonempty **cyclic interval** of (δ_1, …, δ_k) has sum zero.
- **Nondegeneracy** forbids zero sums over **every** proper nonempty set of positions. This is the condition "every nonempty proper subsum is nonzero".
- **k = 3.** Every proper nonempty set of positions is a cyclic interval, so the two notions agree. This is why G_3 = C_3 works.
- **k ≥ 4.** The set {1, 3} is not an interval. The realization 0, 1, 1 + t, t of C_4 with t = 2^m (Ruzsa 2011, p. 678) has differences 1, t, −1, −t. Here δ_1 + δ_3 = 0, the realization is injective, and the ratios are unbounded (Prop 9.2). A degenerate zero sum gives a 2-colouring of the edges into two classes with vanishing sums, and integrating each class gives a non-collinear rook embedding of C_k. So C_k is not rook-rigid.
- **What G_k adds.**
  - In the proof of Thm 1.2(b), consider a colouring of the edges whose colour classes are closed under ≍_{4α}. It has vanishing class sums on every route cycle (Lemma 7.1).
  - By Lemma 3.6 it integrates to a rook embedding (g, f − g) of all of G_k at once, and rook-rigidity leaves only the trivial colourings.
  - The route cycles themselves may be degenerate. This already happens for G_4: the U_{2}-realization with f(o) = 0, f(ℓ) = 3, f(r) = 2 and middle values 1, 4 has the route-cycle tuples (1, 2, −1, −2), which is degenerate, and (4, −1, −1, −2), which is nondegenerate (§9.2).
  - Nondegeneracy enters only through Lemma 7.1, after splitting.

## 3. Literature: what was checked and how

Levels of verification:
- **meta**: bibliographic data confirmed via Crossref or zbMATH Open, or both.
- **abs**: the abstract was read.
- **full**: the cited statement was read in a full text (publisher, author or arXiv version).

| Reference | Used for | Level |
|---|---|---|
| Evertse 1984 (Compositio 53) | finiteness of nondegenerate sums | meta (zbMATH Zbl 0547.10008); standard statement |
| van der Poorten–Schlickewei 1991 (J. Austral. Math. Soc. A 51) | same | meta |
| Evertse–Schlickewei–Schmidt 2002 (Ann. of Math. 155); Amoroso–Viada 2009 (Duke 150) | explicit upper bounds for the number of solutions | meta |
| Schmidt 1980 (LNM 785); Schlickewei 1977 (Arch. Math. 29) | subspace theorem and its p-adic generalization | meta (zbMATH 0421.10019, 0365.10026) |
| Baker–Wüstholz 1993 (Crelle 442); Yu 2007 (Forum Math. 19) | linear forms in logarithms, archimedean and p-adic | meta (zbMATH 0788.11026, 1132.11038) |
| Győry–Yu 2006; Evertse–Győry 2015; Evertse–Győry–Stewart–Tijdeman 1988 | background on unit equations | meta |
| Evertse–Győry 1988 (Acta Arith. 50) | §4 (unit equations as decomposable form equations); Lemma 2; Theorem 2′ with conditions (2′.1) and (2′.2), the definitions of 𝓛-admissible and 𝓛₀-degenerate subspaces | full (OCR of a scan of the published version; an earlier version of this table said "author version", which was wrong) |
| Bajpai–Bennett 2024 (Acta Arith. 214) | Thm 1: effective five-term equations, S a set of places containing all infinite places, at most three; four terms attributed to Vojta's thesis | meta + full (arXiv 2308.05162) |
| Győry 1980 (Publ. Math. Debrecen 27); Győry 1982 (Publ. Math. Debrecen 29); Győry 2008 (Funct. Approx. 39) | origin of the graphs; survey | meta (Crossref, zbMATH); the content is attributed only as "introduced" and "used for decomposable form equations", following Ruzsa 2011 and GHT 2014 |
| Ruzsa 2011 (Publ. Math. Debrecen 79) | Thm 3.1 (p. 678: odd cycles iff 2 ∈ S; bipartite for 2 ∉ S); the C_4 example (p. 678); Thm 3.2 (p. 679); dyadic splitting (pp. 679–680); attribution of the graphs to Győry | full |
| Győry–Hajdu–Tijdeman I 2014 (JCTA 127; arXiv 1408.5873) | §5 (Thms 5.1–5.5): finiteness for graphs held together by triangles; representability results | full (arXiv:1408.5873v1; not compared with the published version) |
| Győry–Hajdu–Tijdeman II 2016 (Acta Math. Hungar. 149) | S-equivalence (§2); definition of "doubly connected" (§4); Thm 5.1 (a ⇔ b ⇔ c) and its proof in §10; Theorem C (derived there from a 1988 Compositio paper of Evertse–Győry, not from the Acta Arith. paper above); §7, effective results for △-connected graphs (Thms 7.1, 7.2) | full (author version dated 24 April 2016; not compared with the published version) |
| Ćustić–Hajdu–Kreso–Tijdeman 2015 (Acta Math. Hungar. 146; arXiv 1409.2218) | Thm 1.2 (S = {p}: nondegenerate induced cycles of length n iff n ≡ 2 mod p − 1); Thm 1.8 | full (arXiv version) |
| Bertók–Győry–Hajdu–Schinzel 2018 (JNT 192) | vanishing sums of units in number fields | abs |
| Klavžar–Lipovec–Petkovšek 2002 (Discrete Math. 244) | definition of S-prime; §2 (bowtie); Cor. 2 (matching cut, from Lamprey–Barnes); Cor. 5 (basic S-prime = minimal); §3 (only K_3, K_{2,3} on ≤ 6 vertices); Thm 6 (A_n) | full |
| Lamprey–Barnes 1981 (Networks 11) | quasiprime graphs | meta; content via KLP |
| Lamprey–Barnes 1995 (Congr. Numer. 109) | basic S-prime graphs | meta (zbMATH 0904.05075); content via KLP |
| Brešar 2000 (ENDM 5), 2004 (Discrete Math. 282) | S-prime graphs of connectivity 2. 2004: Def. 1 ((weakly) u,v-critical graphs); Props 2.3 and 2.4 (identifications at two vertices; for Prop 2.4(ii) the proof is indicated as similar to that of Prop 2.3); Fig. 1 (P_3 and C_4 with a pendant edge are basic weakly u,v-critical, C_4 is basic u,v-critical); Thm 3.1 (basic S-prime graphs of connectivity 2); Thm 4.1 (pendant edges); §4 (arbitrarily large diameter); Thm 5.2 (simple S-prime graphs and extensions). No edge counts. | 2004: **full** (read on 2026-12-12 in the publisher's open-archive version; not published here). 2000: zbMATH summary only. |
| Klavžar–Peterin 2005 (J. Graph Theory 49) | characterization of subgraphs, induced subgraphs and isometric subgraphs of Hamming graphs | abs (the abstract as shown on bohrium.com, zendy.io and the author's preprint page at users.fmf.uni-lj.si) |
| Hellmuth 2013 (Discrete Appl. Math. 161; arXiv 1205.0991) | recognizing S-prime graphs is coNP-complete | abs |
| Hellmuth–Ostermeier–Stadler 2012 (Discrete Math. 312) | diagonalized products of S-prime graphs | meta; content **not read** |
| Farley–Proskurowski 1984 (Congr. Numer. 41) | the bound ⌈3(n−1)/2⌉ for graphs without a matching cut, and its sharpness | meta + zbMATH review (Zbl 0546.05037); Bonsma's EuroComb 2005 note, read in full, describes the result and the proof |
| Bonsma–Farley–Proskurowski 2012 (J. Graph Theory 69) | another proof of the bound; characterization of the extremal graphs | abs (Crossref, zbMATH 1234.05127) |
| Duffin 1965 (J. Math. Anal. Appl. 10) | series-parallel networks (background) | meta; theorem not read; the manuscript proves what it uses |
| Diestel 2017 (GTM 173), Ch. 3 and 12 | 2-connected graphs, tree-width and minors (standard) | meta |
| Hammack–Imrich–Klavžar 2011 | Cartesian products (background) | meta |
| de Moura–Ullrich 2021 (CADE 28) | Lean 4 | meta |

**Versions used.** For Bajpai–Bennett 2024, Ćustić–Hajdu–Kreso–Tijdeman 2015 and Győry–Hajdu–Tijdeman 2014 we used the arXiv versions, and for Győry–Hajdu–Tijdeman 2016 an author's version dated 24 April 2016. Theorem and section numbers in the manuscript refer to these versions, and §11 of the manuscript says so.

**Bibliographic check (2026-12-12).** `references.bib` has 35 entries, and all of them are cited in `main.tex`.
- **DOIs.** All 32 DOIs resolve via Crossref. Title, year, volume, pages and author family names agree with Crossref.
- **Expected deviations.** The remaining differences are all explained:
  - Crossref gives the volume of Crelle 442 as "1993".
  - Crossref gives only the first page for Ann. of Math. 155.
  - Crossref's titles contain OCR or MathML artefacts for Schlickewei 1977 ("The2-adic" for 𝔭-adic) and for Hellmuth–Ostermeier–Stadler 2012.
  - Crossref gives the online date 2022 for the digitized Győry 1980 and 1982 papers.
  - Crossref lists no authors for Baker–Wüstholz 1993 and Schmidt 1980; zbMATH confirms them.
- **Entries without a DOI.** Evertse 1984 (Zbl 0547.10008), Farley–Proskurowski 1984 (Zbl 0546.05037) and Lamprey–Barnes 1995 (Zbl 0904.05075) were checked in zbMATH Open.

No theorem number, page or quotation in the manuscript rests on memory alone; each was checked at the level stated above.

## 4. Preprints and announcements cited in `009_novelty.md`

- **Hexagon 2612.00881v1.** Marked as withdrawn on its Hexagon page. The page's metadata lists AI systems among the creators. Not cited.
- **Hexagon 2612.01090v1 and 2612.01143v1.** Both are conditional on an announced effective subspace theorem (their Thm 2.1) whose proof is not public. Not cited.
- **Alpöge, announcement of 7 December 2026.** Lean statements whose proofs are `sorry`. Not cited.
  - The first draft of the manuscript said that announcements of an effective version had appeared.
  - Simulated referee A asked for a reference or deletion, and the sentence was deleted.
  - The manuscript now says only that effective results for four or more terms in general "seem to require" an effective subspace theorem.
- **Hexagon in general.** Not peer-reviewed.
- **Dong–Shafrir, arXiv 2505.19141**, *S-unit equations in modules and linear-exponential Diophantine equations*.
  - Verified via the arXiv API on 2026-12-12.
  - It treats S-unit equations over modules over Laurent polynomial rings, and decision problems.
  - Not related to the present question. Not cited.

## 5. Corrections and residual risks

1. **Misattribution in `009_novelty.md`.** Item 4 attributes *Diagonalized Cartesian products of S-prime graphs are S-prime* to Klavžar, Lipovec and Petkovšek. The paper is by **Hellmuth, Ostermeier and Stadler** (Discrete Math. 312 (2012), 74–80; verified via Crossref). The historical note is left unchanged, and the manuscript cites the correct authors.

2. **Attributions corrected during the revision.**
   - The C_4 example and the parity argument for 2 ∉ S are Ruzsa's, and are now cited as such.
   - The graphs were introduced by Győry, and Ruzsa studied them over ℚ. The first draft said that Ruzsa introduced them.
   - The qualitative content of Thm 1.2(b) is now attributed (claims 12 and 14). Since the second revision it is derived explicitly from Evertse–Győry 1988, Thm 2′.
   - The matching-cut bound is credited to Farley–Proskurowski 1984 (round 2, simulated referee B).

3. **Rook-rigidity of G_k from known characterizations (settled after round 3).**
   - Brešar 2004 was read in full on 2026-12-12. By its Thm 4.1 and Prop 2.4, induction over the arms shows that G_k is basic S-prime for k ≥ 4. The manuscript gives this derivation in the new Remark 4.8 and says so in §1.5 and §11.3.
   - So claims 2 and 3 are *Standard*. The graph-theoretic contribution of the paper reduces to direct proofs (formalized for Thm 4.2), the edge bound for proper subgraphs in Prop 4.7, and the choice of G_k for the arithmetic transfer. The arithmetic content is unaffected.
   - G_k, its route cycles and edge counts do not occur in Brešar's paper. Every basic S-prime graph built from paths of length 2 by his operations has 3(n−1)/2 edges (our count, Remark 4.8), so edge-minimal basic S-prime graphs were implicitly available there.

4. **Qualitative content.**
   - For U_S, everything is qualitatively implied by the known finiteness theorems.
   - Claim 12 is qualitatively a case of Evertse–Győry 1988, Thm 2′, and close to the GHT 2016 framework; the manuscript now says so explicitly and proves the translation.
   - The paper's value lies in:
     - the explicit two-way transfer for arbitrary admissible U;
     - the direction (a), for which we found no analogue in those papers;
     - a single sparse graph for length k;
     - the formalization.
   - A referee may judge this a modest advance.

5. **Search coverage.**
   - MathSciNet was not available.
   - Google Scholar and Semantic Scholar were not searched systematically.
   - The monographs (Evertse–Győry 2015; Hammack–Imrich–Klavžar 2011) were not searched in full.
   - A statement that replaces the extra conditions of Evertse–Győry 1988 §4 by injectivity in a single graph could exist in the literature on decomposable form equations under different terminology.

6. **Origin of the work.** The research and the manuscript were produced with substantial AI assistance. Every claim was re-derived, and the formal part was rebuilt. The arguments still need checking by human experts.
