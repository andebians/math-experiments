# Preliminary capability audit and dependency map

> **Note of 9 December 2026 (revision 2).** This file was written for revision 1 (8 December 2026). Below this note its text is unchanged. It was not audited again for revision 2: neither the inventory of the 41 statement files nor the opportunity table was re-checked. Revision 2 changes what rows 1 to 3 of the opportunity table refer to. Row 1: the height bound is now M^(n−6) ≤ 9·T_3(90)·H^2 for n ≥ 6, with a version for every n ≥ 4, in place of M^(n−6) ≤ 27·T_3(90)·H^6 for n ≥ 7, and it is checked in Lean under hypothesis A. Row 2: the finite-box and constant-tail statements are now theorems checked in Lean under A, with uniqueness under I; "Cornelissen 1999" there refers to a remark of one sentence without proof. Row 3: the words "polynomial-time" are withdrawn; what remains is an inequality (Theorem 6.7 of the note) and no statement on running times. "README" in this file means [README.md](README.md), which was rewritten for revision 2 and still gives the pinned mirror, the statements A and I and the tower notation T_j. Details: [note.pdf](note.pdf), sections 8 and 12.

> **Referee report of 9 December 2026, and how each point was resolved.** Before publication a second AI model instance refereed revision 2. It read the five Lean proof files and the two upstream statement files, compiled the package again from the sources, repeated the axiom check with a file of its own, derived the hand proof of the main inequality again, and ran a numerical test of its own (205,773 cases). It worked from the Lean package and from a written summary of the statements and proofs; it did not read the final text of the note, the README or the experiment page. This is a review by an AI system, not by a human expert. Its verdict: no error in the theorems; two gaps in the prose (G1, G2); eight minor points (M1 to M8). Each point was checked by the authoring AI system before the text was changed.
>
> - **G1.** Finding: a summary sentence said that for very large exponents the image is a fixed finite set. This is false, since the image contains all n-th powers. Resolution: the sentence stood in a working summary and is in no file of this directory. The published texts state the theorem as it is proved: for n ≥ 10 + T_2(90) + 2L, a number of height below 2^L is a value if and only if it is one of −4, …, 4 (n odd) or one of 0, 1, 3, 4 (n even). The note (introduction and section 6) and the README now say explicitly that the image is infinite for every n.
> - **G2.** Finding: in the theorem `decode`, hypothesis I is redundant except for numbers of very large height. If 9·T_3(90)·H(z)^2 < 2^(n−6), all preimages lie in {−1, 0, 1}², and for odd n the preimage is unique under A alone. Resolution: verified. Two Lean theorems were added, `preimage_unique_tail` (the corollary proposed by the referee) and `preimage_unique_tail_explicit`; the note has a new Theorem 6.6 and a new Remark 5.6; the sentence on injectivity in the novelty section was reworded. The package was rebuilt cleanly, and the axiom check, the source scan and the kernel replay were repeated for all 67 theorems.
> - **M1.** Finding: step 3 of the hand proof did not state that the three numbers to which abc is applied are pairwise coprime. Resolution: added.
> - **M2.** Finding: "sharp" in file and theorem names suggests optimality, which is not shown; the referee's tests cannot even distinguish the factors 3^(j+2), 9, 243 from smaller ones. Resolution: the note and the README say that "sharp" means sharpened with respect to revision 1 and that no optimality is claimed, for the exponents or for these factors. The names were not changed.
> - **M3.** Finding: the title and words such as "decoding" and `searchBound` keep an algorithmic reading. Resolution: the title was changed to "A Conditional Height Bound for Preimages of (x, y) ↦ x^n + 3y^n". The note says that `decode` and `searchBound` name a statement and a number, not procedures; a comment in `lean/Decode/Decoding.lean` says the same.
> - **M4.** Finding: ranges that suggest content. The height bounds are trivially true for n ≤ 3; the hypothesis of the first two tail theorems cannot hold unless n ≥ 10 + T_2(90). Resolution: verified; Remarks 3.6 and 6.3 of the note.
> - **M5.** Finding: three imprecise statements on the papers of Cornelissen and Poonen. Resolution: verified at first hand in Proposition 8 and Remarque 10 of Cornelissen's note and in the introduction of Poonen's paper; section 10 of the note and the README were reworded.
> - **M6.** Finding: two standard references were missing. For n ≥ 4 every number has finitely many preimages without any hypothesis, by Faltings's theorem; that abc implies such finiteness is due to Elkies (1991). Resolution: a paragraph was added to section 10 of the note and is marked as not formalised. The bibliographic data of Faltings's paper were compared with a public catalogue. The paper of Elkies was not read; the catalogue confirmed author, journal, year, issue and first page.
> - **M7.** Finding: the list of corrections to revision 1 has 11 items, not 12. Resolution: the note lists 11 corrections; that this file was not audited again is said separately.
> - **M8.** Finding: numerical tests of this size cannot probe the constants of the abc statement, since no final inequality fails when the constant is replaced by 1. Resolution: stated in section 8 of the note; confirmed by the authoring system on a smaller range (9,583 primitive triples).
>
> Left open: the referee did not read the final texts; it did not repeat the kernel replay; the changes made after its report were not refereed again.

Source: the pinned mirror in README.md; source declarations read as untrusted text. This inventory covers the 41 named statement files, but is not an exhaustive semantic audit of their custom definitions or a proof that they match their classical names. Explicit constants mean computability, not feasible runtime. Finiteness, cardinality bounds, height bounds and algorithms are distinct. T_j is the tower notation in README; ack denotes the source Ackermann function. D denotes an absolute discriminant, d field degree, unless otherwise indicated.

| File (without .lean) | Capability and caveat |
|---|---|
| AbcInequalityRationals | Exact statement in README; uniform positive coprime triples, all j≥0. |
| AbcInequalityFields | x≠0,1, normalized height and finite-place radical over degree d; slopes 1+1/(n+1) on radical plus root discriminant; tower constants T3(((d+3)!)^(80(d+1))(n+2)^(d+1)) and T2(((d+3)!)^160(n+2)^2); variants with degree dependence. |
| AbcInequalityRelative | Relative degree r; slope 1+1/(n+1), discriminant of base and degree terms; T2(((r+3)!)^160(n+2)^2) coefficient; all-degree variants. |
| ArtinHolomorphy | Nontrivial irreducible representations of finite Galois extensions; entire continuation matching Euler product. Not automorphy. |
| BogomolovMiyaokaYau | Stable curve models, computable determinant-degree/node estimates in discriminant and bad primes; model hypotheses matter. |
| BombieriLangConjecture | General-type schemes: exceptional or bounded points, ack(17,g+5); hyperbolic finiteness and log-general-type versions. |
| BombieriLangHeights | Bounded complexity projective/log settings, ack17/19/21; partial recursive hyperbolic algorithm with stated promise, not a hyperbolicity recognizer. |
| BombieriLangHypersurface | Exceptional hypersurface with ack17/19 bounds; sized data assumptions. |
| ClassGroupsAndFields | Fixed-degree counts, discriminant multiplicity and l-torsion O(D^(1/(g+1))), total O(X^(1+1/(g+1))), Malle index≥a exponent 1/a+1/(g+1), unramified outside m count O(m^(1/(g+1))); tower constants. Counts do not give efficient listing. |
| DedekindConjecture | Entire zeta quotient for field towers; compositum/intersection ratio. |
| EffectiveFaltings | Off infinite cosets, bounded heights given chart/cutout/addition-law data; computable a(b)≤ack(17,b+5). |
| EffectiveFaltingsCosets | Off-coset bounds/list/cutout degree (g+2)^(2(g+2)^2), ack17/18; effective coset recognition not automatic. |
| EffectiveMordell | Geometrically irreducible plane curve, HasLargeHeight uses Riemann–Roch genus≥2; deg≤δ, coeff h≤H, coordinate h≤(15δd)^(2·10^9 d)(1+H+log D)+(15δd)^(4·10^16 d); separate genus equivalence. |
| EffectiveMordellSharp | Smooth plane degree≥4, special squarefree superelliptic hypotheses; exponents 2·10^8 d and 4·10^15 d; all-degree bounds δ^(2^420)(H+root discr+polylog d [+S term]); Siegel with 2g+n>2 and S-integral. |
| EffectiveRidout | Irreducible integer polynomial degree d≥2, real root, coprime x≠0,y>0, finite prime set S; threshold log y≥C(1+log coefficient L1+sum log p); product of error and p-adic norms >y^(-2−1/(t+1)). C=2^(((d+t+2)^((2d+4)^(24(t+1)^2+2))+2)^16000). |
| EffectiveRoth | Irreducible integer polynomial degree d≥2, real root; log y≥T(1+log coefficient L1), T=2^(2^64(n+1)^6(floor(log2(d(n+1)))+2)^5); strict error >y^(-2−1/(n+1)); no coprimality hypothesis. |
| EffectiveShafarevich | Curve genus≥2, good outside S; plane model deg≤8g−8; sum coeff heights≤ack(28,g+d+5)(1+sum log Norm S/d+log D). |
| EffectiveSubspace | Independent frames, r≥2, R forms over degree d. Normalized product ≤exp(−(r+1/(n+1))d h(x)), h(x)>B(1+h(L)+log D+sum log norms), implies nonzero y·x=0, h(y)≤4^r(r+1)^2(1+h(L)); B=2^((16(r+R+1))^(3r+70)(d+1)^7(n+1)^6(floor(log2((d+1)(n+1)))+1)^7). Projective height. |
| ErdosSzemeredi | Three nonempty sets, 0 not in A,C, sizes≤N, N≥T9(10^9(n+1)^2+d); one sum/product exceeds product of cardinalities times N^(-1/(n+1)); h-term variant with T9(10^9 h^4(n+1)^2+d+1). |
| ExtendedRiemannHypothesis | Entire extension of (s−1) Dedekind zeta; zeros with Re>0 have Re=1/2. |
| FourTermEquation | N≥7, N≠8; nonzero coeffs, no vanishing pair; sum c_i x_i^N=0 implies N logHeight x≤logHeight(c^-1)+ack(13,28) support count+ack(13,d+29)(1+log D). |
| FueterPolyaConjecture | Integer pairing, rational non-bijection, large odd exponent injection. Distinguish from explicit version. |
| FueterPolyaExplicit | Exact I in README; injectivity, not inverse computation. |
| HeightConjecture | Abelian stable/Néron heights, ack28; auxiliary stability/sharpness/family statements. |
| LangSilvermanConjecture | Generating points/regulator lower bounds relative to model heights, non-torsion height gap/count for rank≤r; B=(2d)^ack(32,dim). |
| MordellPlaneCurves | Explicit coordinate height as EffectiveMordell; without its separate genus equivalence. |
| PolynomialValues | Rational bivariate polynomial bounded below on integer pairs: distinct values |v|≤N ≤ C N/sqrt(log N), existential real C; sector bijections degree two, rational slope in one sector. |
| SerreUniformityQuestion | Non-CM period-lattice condition; SL containment and GL away from discriminant; rational threshold 2^(2^161), not 37. |
| ShafarevichVarieties | Good reduction smooth hypersurface counts/Szpiro; general type/rigid with computable G, finite representatives, extension/model bounds. |
| SharpMordellConjecture | Pointed/discriminant inequalities; custom height identities, nested/ack19; equivalence needs further audit. |
| SkolemPositivity | Recurrence classes with computable thresholds, order≤5 and simple list positivity/ultimate positivity; not arbitrary repeated-root positivity. |
| SkolemProblem | Computable zero existence, full finite/progression zero set, explicit first-zero bound order+coeff/init magnitude; simple sign threshold/finite positivity. |
| SzpiroConjecture | Field inequalities, computable constants; Q globally minimal W: max(|c4|³,c6²,1728|Δ|)≤B^12, B=6(K(36N)^(1+eps))^(1/(2(1−5eps))), eps=1/(n+6); custom conductor. |
| SzpiroConjectureSharp | Further j-height/generalized/Faltings h≤log B, Tamagawa≤(2k)^(2^k)B^(12/k). |
| TorsionConjecture | Dimension g and degree d: rational and specified CM-fixed torsion count≤(ack(6,g+9)d)^ack(6,g+9); CM identities. |
| UniformBombieriLang | Bounded weight, finitely generated fields, ack(23,σ+1) vanishing polynomial/exceptions/count under hypotheses. |
| UniformMordellCount | Uniform count≤jump^16(b↦ack(4b+21,b+5))(g+d). |
| UniformMordellCountSharp | ack(11,g+d+5) point count; many points imply bounded model. |
| VojtaConjecture | Tower and both-degree forms: proper exceptional locus independent of S/local Weil functions for bounded relative degree; arbitrary degree C log(2d)^B(1+root discr) with existential C. |
| ZilberPinkConjecture | Pure/mixed data, finite optimal loci; count and component/cutout weight ack(26,δ+s+1). |
| ZilberPinkHeights | Model/equation/cutout heights ack(26,b+s+1) in pure/mixed settings. Not automatically listing algorithm. |

No standalone absolute-shtuki file was identified. Complex custom predicates, constants, and exact quantifier orders beyond selected hypotheses need additional audit.

## Opportunity graph (24 edges)

Labels: D = derived in this note; K = known direction/direct corollary or already announced, not novel; P = prospective, requires further proof and literature audit. Scores below are heuristic.

| # | Dependency → opportunity | Status / literature anchor |
|---|---|---|
| 1 | rational abc → uniform polynomial fiber height bound | D; classical generalized Fermat method |
| 2 | #1 + explicit injection → finite/constant-tail exponent decoder | D; Cornelissen 1999 |
| 3 | #1 + explicit injection → polynomial-time promised high exponent recognition/unique inversion | D; novelty uncertain |
| 4 | effective Mordell → rational-point listing on certified genus≥2 plane curves | K; Alpöge–Lawrence 2408.11653 |
| 5 | effective Mordell → rational polynomial collision decision for high-genus off-diagonal curve components | P; Poonen 0902.3961, conditional algorithmic Mordell |
| 6 | effective Roth → list all exceptional convergents above a fixed approximation exponent | K |
| 7 | effective Ridout → cutoff on long relative constant-digit blocks of algebraic numbers | P; doi:10.1016/j.crma.2011.12.002 (related digit bounds) |
| 8 | effective subspace → list small hyperplanes by Northcott enumeration | K, height bound not efficient |
| 9 | effective subspace → higher-term S-unit search via induction on subsums | P; degeneration must be handled |
| 10 | Skolem zero sets → simultaneous Skolem via semilinear intersection | K; LICS 2026 simultaneous Skolem literature |
| 11 | Skolem zero sets → eventual equality on arithmetic progressions | K |
| 12 | Skolem positivity → safety checks for simple linear recurrences | K, input restrictions |
| 13 | abc → explicit primitive-divisor cutoff for fixed dynamical orbit | P; Gratton–Nguyen–Tucker 1208.2989 |
| 14 | abc → non-Wieferich primes in progressions | K; Murty 2013 related literature |
| 15 | abc → effective search for squarefree polynomial values | P; Krumm–Pollack, pollack-math.net/twists.pdf |
| 16 | abc → finite generalized Fermat/Beal regions | K; Laishram–Shorey 1112.2461; stronger constants there cannot be imported |
| 17 | abc → Nagell–Ljunggren restricted search | P; exponent and gcd control needed |
| 18 | abc → Goormaghtigh restricted search | P; uniform exponents not established |
| 19 | Vojta → bounds for integral points in dynamical orbits | P; Yasufuku, vojta_dyn.pdf; doi:10.1017/S0305004124000392 |
| 20 | Bombieri–Lang heights → search on certified hyperbolic exceptional complements | P; promise cannot be dropped |
| 21 | sharp Mordell + Shafarevich → finite model-and-point enumeration | P; representation/isomorphism checks needed |
| 22 | Zilber–Pink heights + conjecture → bounded complexity modular optimal loci | P; arXiv:2510.09603; numdam.org/articles/10.24033/asens.2296/ |
| 23 | Szpiro → finite enumeration of elliptic models with bounded conductor | K; effectivity not complexity |
| 24 | Erdős–Szemerédi → quantitative obstruction to small sum/product tables | K, no general computational lower bound |

## Selection

Scores (significance, tractability, tentative novelty, low verification cost; 1–5):

1. Joint #1–3 (4,5,3,5): direct elementary proof, explicit strength, cross-disciplinary promise algorithm. Chosen.
2. #13 (4,3,2,3): promising but conditional primitive divisor theorem known; requires detailed constant tracking.
3. #5 (3,4,2,3): collision components only, general algorithmic Mordell may subsume it; multivariate variants require higher-dimensional geometry.

Novelty checks included exact polynomial, decoding, image decidability and height-bound searches; Cornelissen and Poonen found before selecting. AI-repository searches included github.com/openai/math and surfaced AlecKriebel/Math and lefttosolve2/open-math-agents. These were not exhaustively audited; the absence of a search hit is not novelty evidence sufficient for priority. Contemporary cross-check: https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/ . Further literature anchors: https://arxiv.org/abs/2504.14413 (Skolem), https://www.cck.dendai.ac.jp/~yasufuku/vojta_dyn.pdf (Vojta dynamics), https://swc-math.github.io/aws/1998/98Frankenhuysen.pdf (abc and effective Mordell). Prospective edges are not proofs.