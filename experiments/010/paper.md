# Reconstructing power maps from exponent pairs

### Math Experiments · Experiment 010 · Revised draft 8 · 13 December 2026

**Abstract.** We give a self-contained affirmative answer to Problem 6.1 of [1], a separation already known [2,7,8]. Our groups of exponent 42 and order 3,402 match every power individually but fail 98 of 861 pairs. For a product of three distinct primes, one pair and one image size recover the simultaneous system if one pair of colours has uniform commutation. The unrestricted pairwise implication remains open. A computer-assisted proof conditional on the GAP catalogues SmallGrp and PerfGrp gives 2,058 as the least order at exponent 42 where isomorphic square graphs fail to determine all powers up to one bijection.

## 1. The common witness problem

For a finite group G let Pow<sub>t</sub>(x) = x<sup>t</sup>. A witness for a list T is a bijection f from G to H satisfying

> f(x<sup>t</sup>) = f(x)<sup>t</sup>   for every x in G and every t in T.

Write G ≡<sub>k</sub> H when each list of length k has a witness, allowing repetitions. Write G ≡<sub>∞</sub> H when one witness works for all integers. The distinction lies in the order of the quantifiers. Even if every two maps can be matched, the bijections chosen for overlapping pairs need not agree on their shared map.

Larson [6] and Fernandes, Qureshi, Reis and Ribas [1, Problem 6.1] study the individual and simultaneous relations. Their separation is known [2,7,8]. Experiment 004 [2] asks about the intermediate pairwise relation studied here. Reconstruction means recovering all power maps up to one bijection. Multiplication need not be recovered.

**Main results.** Section 3 reduces pairwise equivalence to nine tests at exponent 42. Section 4 proves Theorem A. By Theorem B (Section 5), if the exponent is a product of three distinct primes, a counterexample must have both commuting and noncommuting active pairs on every side. It covers 498 of 607 catalogue groups through order 2,000. The criteria of Sections 6–8 cover the other 109 (Section 9.4). Section 9 counts types for [1, Problem 6.3] and Section 10 proves the sharp bound for squaring.

**Status.** AI-generated research manuscript under human direction. The arguments have not received independent expert review or formal verification. No priority claim is made.

---

## 1.1. Where exponent pairs fit

In [1, Definition 1.5 and Theorem 1.7], simultaneous equivalence gives the partition P<sub>2</sub> = P<sub>3</sub> = P<sub>4</sub> and individual equivalence gives P<sub>5</sub>. Write Π for the partition by exponent pairs. With finer partitions on the left we have

> P<sub>2</sub> = P<sub>3</sub> = P<sub>4</sub> ≤ Π < P<sub>5</sub>.

Problem 6.1 of [1] asks about separation of the endpoints. Problem 6.2 asks for further intermediate invariants, including a partition strictly between these endpoints. Neither question specifies the two-exponent test. Examples of order 288 already separate Π from P<sub>5</sub> [2]. The order-486 pair with indices 103 and 236 was also found in [2]. We give a uniform construction containing it and classify all separating lists for two extensions of exponent 42. Whether Π is strictly coarser than P<sub>2</sub> remains open.

**Theorem A.** For each n ≥ 2 there are two groups of exponent 42 and order 14 · 3<sup>2n+1</sup> whose individual power maps are isomorphic for every integer exponent. A list of exponents fails to have a common witness exactly when it contains both of the following kinds of entries, taken modulo six.

> X only     3                        Y only     2 or 4

Here “only” refers to the primes 2 and 3. The entries may retain or delete the 7-component independently. Among the 861 unordered pairs of distinct residues modulo 42, exactly 7 · 14 = 98 fail. For all the other pairs together, two bijections suffice in the sense that one or the other works for each pair.

**Two versions.** The construction allows a central cyclic factor of order seven or an action by inversion on that factor. At n = 2 each version has order 3,402. Omitting the factor gives examples of exponent six and order 486 at n = 2. The theorem describes a whole list of maps, so a single pair already detects every failure within each comparison.

**Idea.** Individual powers can forget how the neighbourhoods of different involutions overlap. We arrange for both degree distributions to agree while the numbers of distinct neighbourhoods differ. A pair of projections sees the actual neighbourhoods. Two explicit matchings show precisely which lists lose this information.

---

## 2. Primary coordinates and the data in a pair

Unless specified otherwise, G and H have exponent 42. An axis of colour p is the set of elements of order dividing p. Write X, Y and Z for the axes of colours 2, 3 and 7. The graph uses disjoint copies, each with the identity 1 marked. A point is active if it differs from 1. Two points of different colours are adjacent, or compatible, exactly when they commute. A face consists of all compatible pairs on two specified axes, including missing coordinates represented by 1.

The Chinese remainder theorem gives the three projections

> π<sub>2</sub>(g) = g<sup>21</sup>,     π<sub>3</sub>(g) = g<sup>28</sup>,     π<sub>7</sub>(g) = g<sup>36</sup>.

The projected elements commute and multiply to g since the exponents sum to 1 modulo 42. Conversely multiplying a pairwise compatible triple recovers the triple under projection. Power t deletes a coordinate if p divides t and otherwise acts there by a unit modulo p.

**Proposition 1 (graph criterion).** For any common exponent that is a product of three distinct primes, use the corresponding axes and projections (residue one at the chosen prime and zero at the others). Then G ≡<sub>∞</sub> H if and only if their tripartite graphs admit an isomorphism preserving colours and the three marked identities.

**Proof.** An all-power witness preserves the identity and the images of the three projections. An edge is characterised by simultaneous occurrence as two projections of a point, so adjacency is preserved in both directions.

Conversely partition each colour by equality of the two opposite neighbourhoods, keeping 1 separate. We call the parts classes. Each unmarked class is a union of whole generator sets of cyclic subgroups of order p, since centralisers agree on generators. The graph isomorphism identifies classes of equal size. Match their generator sets and send generators to generators, extending by powers. These replacements preserve every edge and nonedge because incidence is constant on products of classes. Multiply the images of the primary coordinates. This gives a bijection on compatible triples respecting all deletions and unit actions, as required. □

The same reasoning applies to squarefree exponents with any number of primes, taking a separate colour for each prime. For exactly two primes a single pair of projections records the full graph. At exponent 6 take (3,4). Three primes are the first squarefree case where the two projections no longer give all edges.

---

## 2.1. What an exponent pair reveals

**Weights.** Two single-axis projections identify their images and the common identity. The number w(u,v) of points with projections u and v vanishes for an incompatible pair. Otherwise it is the number of common neighbours on the remaining axis, including 1. Each entry against 1 is a degree on that remaining axis.

**Cuts.** Another pair projects onto one axis and acts on the opposite face by a unit after deleting that axis. For each cut in Theorem 2 the sixth iterate of the second map projects onto the face, since the two surviving unit orders divide six. A witness identifies the incidence between axis and face, since an incident pair of projections specifies one point. It also intertwines the face permutation.

The cut (21,2) is particularly useful. Squaring on the odd face has periods 1, 2, 3 and 6 on the identity, the active Y axis, the active Z axis and the mixed points respectively. It thus records both XY and XZ on a common X. It need not label a mixed point by its two endpoints. The sixth iterates of the second maps in the three cuts have exponents 22, 15 and 7 respectively, reduced modulo 42.

**Why 42?** The smaller three-prime exponent 30 has a complication. Squaring on the face of colours 3 and 5 gives periods 2, 4 and 4 for the two active singletons and a mixed point. More generally the two local unit orders divide 2 and 4 respectively. Their least common multiple always equals one of them. No single face unit distinguishes all three supports by period. This limits this particular decoding step. It does not imply a negative answer at exponent 30.

Squarefreeness also matters. A repeated prime in the group order is harmless if the exponent is squarefree. For instance, on a cyclic subgroup of order four squaring a generator leaves an involution. Deletion or permutation alone does not describe that action. The order-288 example in [2] has exponent 12.

**Terminology.** A rooted diagram is a bipartite graph with one marked point on each side. Its type is its isomorphism class preserving sides and marks. A row of an incidence matrix is the set of columns incident with its index, equivalently its binary indicator vector. A type of a function is a fibre, so points of a common type have equal function values. In numerical matrices equal rows mean equality of every entry. When matching an axis of such a matrix one may adjust within equal rows to respect units if rows are constant on generator sets. The column version is identical.

---

## 3. Nine tests for all exponent pairs

**Theorem 2.** At exponent 42, G ≡<sub>2</sub> H holds if and only if each of the following nine pairs has a witness. In each row p is the distinguished prime.

> p = 2      link (7,15)       weight (28,36)      cut (21,2)
> p = 3      link (7,22)       weight (21,36)      cut (28,9)
> p = 7      link (15,22)     weight (21,28)      cut (36,35)

**Proof.** Necessity is immediate. Reduce the requested exponents modulo 42. A map retains p if its exponent is prime to p. Use the following cases in order. First look for a commonly retained prime. Failing that, look for a commonly deleted prime. Only then consider complementary supports.

**Case 1. Both retain p.** Write i,j for the other primes. The link maps project to the faces pi and pj. Their composition projects to p, so a link witness matches the fibres over p-axis points. In the fibre over a, the two images are precisely the allowed i and j coordinates paired with a. Their intersection is the base a. Make these images the two sides of a bipartite diagram, marking the copies of a. A pair is incident if realised by a fibre point, which is then unique.

A link witness need not fix 1. For example translation by a central involution commutes with both odd link powers for p = 2. Forgetting a embeds its diagram into the diagram at 1. A fibre of maximum size has as many edges as the latter, so all edges and hence all vertices occur, since each vertex meets the opposite mark. Therefore all largest fibres have the rooted type at 1. We may rematch within this type to pair 1 with 1.

For each rooted type the other bases form whole generator sets, since changing a generator does not change either allowed side or incidence. Pair these sets equivariantly. Choose one rooted diagram isomorphism per matched set, adjusting within equal rows and columns for unit actions. Use the same coordinate choices at every generator in the set and a separate choice at 1. This works for both requested powers. A change of base stays within its generator set, and the remaining coordinates transform by units or deletion to a mark.

---

## 3.1. Deletions and complementary supports

**Case 2. Both delete p.** Use the weight pair of that row. Match the two surviving axes equivariantly within equal weight rows and columns, reserving 1. In each positive cell pair the two points with missing p coordinate and match the remaining points arbitrarily. Both requested powers land on the matched face and depend only on the two retained input coordinates.

**Case 3. Complementary retentions.** For a singleton versus a two-prime face use the indicated cut. Adjust the singleton axis within equal rows, fixing 1. Group face points by equal axis neighbourhood, separating 1. In each class the recorded periods determine the cycle counts for any requested face unit. For the odd face this follows from Section 2. On a face containing 2 the recorded period detects whether its odd coordinate is present, and units fix the 2 coordinate. Match the requested cycles within classes. The incidence matching induces the required bijection. Finally a unit paired with the constant map is handled by the first case applied to the unit twice, since that construction fixes 1. □

---

## 4. Theorem A and the bilinear groups

Let F be the field of odd prime order p. Take A = F<sup>n</sup> and let B and W be vector spaces over F whose dimensions sum to n + 1. For a bilinear map β from A × B to W define K on triples by

> (a,b,w)(c,d,z) = (a+c, b+d, w+z+β(a,d)).

Bilinearity gives associativity by expanding the last coordinate. The zero triple is the identity and the inverse is (−a,−b,−w+β(a,b)). Power k multiplies all coordinates by k and adds k(k−1)β(a,b)/2 to the last one. Thus K has exponent p. The automorphism negating b and w and fixing a has order two. Extend K by an involution s acting this way. Compare the two choices

> β<sub>1</sub>(a,b) = ba,                  β<sub>2</sub>(a,b) = a · b.

For the first map B = F and W = A. For the second B = A and W = F, with the coordinate dot product. The bilinear group law and row obstruction follow [2, Theorem B] and [7]. Here the first map has one-dimensional image for each fixed nonzero a, so it falls outside the surjectivity hypothesis in [2, Theorem B]. Write X for the involutions together with 1 and Y for K. All p-elements are in K by projection to the quotient. Squaring shows that the involutions are exactly x = (0,b,w)s. Multiplying in both orders shows that y = (a,c,z) commutes with x precisely when

> c = 0,                    2z = −β(a,b).

**Rows.** Each involution therefore sees p<sup>n</sup> points of Y. Its row depends exactly on the map a ↦ β(a,b). In the first group there are p distinct such maps, in the second p<sup>n</sup> by nondegeneracy of the dot product. In each group the identity has a further row containing all of Y.

**Columns.** For every nonzero a the map b ↦ β(a,b) has rank one in either construction. For this a, precisely p choices of z at c = 0 each give p<sup>n</sup> commuting involutions, since each fibre has |B|/p choices of b and |W| choices of w. The identity commutes with all p<sup>n+1</sup> involutions, and all remaining columns have none. Thus the column sizes agree as multisets. They are constant on the generators of each cyclic subgroup of order p, since commuting with one generator is equivalent to commuting with all.

---

## 4.1. Two witnesses and an obstruction

Set p = 3. Adjoin a cyclic group Z of order seven commuting with K, with s acting trivially or by inversion. Elements outside K × Z have square in K in the inversion case. The central case is a direct product. Both groups have order 14 · 3<sup>2n+1</sup> and exponent 42. Use commuting primary triples (x,y,z) as in Section 2. In the central case z is free. In the inversion case each active x has seven lifts, one for each multiplier from Z, and can occur only with z = 1. Its Y row is unchanged. When x = 1, both y and z are free. The new active rows thus have unchanged types, with multiplicities multiplied by seven in the inversion case.

**Row matching.** Match the active X points arbitrarily. Within each matched row pair match the allowed Y points by pairing inverse pairs and fixing 1. This is possible by the equal row sizes. Do likewise on the identity row. Keep z unchanged. This bijection respects every power except possibly those deleting X while retaining Y. Indeed if X survives, the row stays fixed and Y is either retained up to inversion or deleted. If both are deleted the result depends only on z.

**Column matching.** Match the Y points preserving column size, pairing inverse pairs and fixing 1. Within each matched column pair match the active X neighbours arbitrarily, using the same matching for y and its inverse. Match 1 to 1 on X and keep z unchanged. The allowed z values depend only on whether x is active. This bijection respects every power except possibly those retaining X while deleting Y. Thus a list missing either kind admits one witness.

**Obstruction.** Take t retaining only X and u retaining only Y among the first two primes. For each output of power t record the set of outputs of power u on its fibre. A witness preserves the number of distinct sets. Write r = 3 or 3<sup>n</sup> for the number of distinct active rows. If either exponent kills Z, the count is r + 1. Indeed the Y component records the whole row up to a unit. Any extra Z outputs are free or trivial according to the row, and when only t retains Z its extra labels cannot change the Y set.

If both retain Z, in the central case each row gives seven distinct sets with different output Z labels. In the inversion case only the identity row splits this way. The counts are respectively 7(r + 1) and r + 7. Each formula distinguishes the two groups. Omitting Z gives the same argument modulo six with r + 1 sets. □

**Other primes.** For any odd p, replace inverse pairs on the p-axis by generator sets and match each set equivariantly. The proof uses only the two retention patterns modulo 2p. With p = 7 adjoin a cyclic group of order three in place of Z, central or inverted. The exceptional residues modulo 14 are 7 on one side and the six nonzero even residues on the other. Each has three lifts modulo 42, giving 54 failing pairs. The row counts are now 7 and 7<sup>n</sup>, and retention of the extra coordinate by both powers gives three labels.

---

## 5. Reconstruction from one pair and one count

**Theorem B.** Let G and H have the same exponent, a product of three distinct primes. Label the axes A<sub>1</sub>, A<sub>2</sub>, A<sub>3</sub> so that the third prime is odd. Suppose in G either every active point of the second axis commutes with every active point of the third, or none of these pairs commute. Then the following two data suffice to establish simultaneous equivalence.

> A common witness for the first projection and power Pow<sub>d</sub>
> Equal image sizes for the third projection

Here d has respective residues 0, 1, −1 at the three primes. No commutation hypothesis is imposed on H. In particular pairwise equivalence suffices, since the second datum follows even from individual equivalence. Either of the last two axes can be chosen third if both primes are odd.

**Proof.** Such a d exists by the Chinese remainder theorem. Composing Pow<sub>d</sub> with itself projects onto the opposite face. The images of this projection and the first meet only at 1. The witness therefore identifies the first axis and the face with their origins and recovers their incidence by simultaneous projection. The fixed points of Pow<sub>d</sub> on the face are exactly A<sub>2</sub> since inversion fixes no active point of A<sub>3</sub>.

Write s<sub>2</sub> and s<sub>3</sub> for the second and third axis sizes, including 1. The moving part of the face has s<sub>2</sub>(s<sub>3</sub> − 1) points in the complete case and s<sub>3</sub> − 1 in the empty case. These are the maximum and minimum since each active third point occurs with the second origin. Equality forces the same alternative in H.

For T contained in A<sub>1</sub> write Fix(T) and Mov(T) for the counts of fixed and moving face points incident with all of T. Write Com(T) for the number of active third points commuting with all of T. Then

> Com(T) = Mov(T)/Fix(T)   in the complete case,     Com(T) = Mov(T)   in the empty case.

In the first case the Fix(T) fixed points give the possible second coordinates independently of the third. In the second case only the second origin is available. Since Fix(T) ≥ 1 all Com(T) are determined. If h(S) counts active third points with exact first-axis neighbourhood S, then Com(T) is the sum of h(S) over S containing T. Descending by size recovers every h(S). Match these classes and the third origin, retaining the witness on the first two axes. The uniform relation completes the graph. Proposition 1 applies. □

---

## 5.1. Scope and reconstruction on catalogue groups

**Restriction on counterexamples.** In a counterexample at a product of three distinct primes, each pair of colours must have both a commuting and a noncommuting pair of active points. Indeed we can always arrange for the third prime in Theorem B to be odd. In Theorem A the odd axes commute throughout. Varying the bilinear map cannot produce a counterexample while the additional odd factor centralises the original odd group.

**Test design.** We applied Theorem B to each of the 607 groups of exponent 42 in the census through order 2,000 (Section 9.3). For each group try the following choices of the three primes in order, the two exponents supplied to the decoder, and the separate exponent used only to count image points.

> (2, 3, 7)       (21, 34)       36
> (3, 2, 7)       (28, 27)       36
> (7, 2, 3)       (36, 35)       28

The decoder receives only the two maps under a common random relabelling and one integer. It tests the two extremal face sizes and otherwise declines reconstruction. It reads the first two axes and their incidence directly. To recover the third axis it suffices to run the descending calculation on the distinct neighbourhoods of moving columns. Every true third-axis neighbourhood occurs among these columns by taking the second coordinate to be 1. Extra candidate sets obtain multiplicity zero.

**Validation.** After decoding, compare the first two marked axes and all their incidences against the original graph. Check the multiset of exact third-axis neighbourhoods towards the first, and independently check the uniform relation between the last two axes. These comparisons verify the entire coloured graph up to relabelling the third-axis points.

> Active colours          Complete          Empty
> 3 and 7                         301                  72
> 2 and 7                         220                  70
> 2 and 3                         107                  27

All 797 eligible reconstructions succeeded. They cover 498 distinct groups (82.0 percent) because several faces can qualify in one group. The other 109 have three mixed relations. These are scope counts for Theorem B. Squaring already separates all negative comparisons within this range. The program coverage.py records the breakdown by order in coverage.txt.

---

## 6. Aligning the two odd axes

**The alignment problem.** Even knowing every two-colour relation up to isomorphism need not tell us which row in one matrix is which row in another. The next lemma isolates exactly what has to agree.

Write ∼ for compatibility. For each of the two ordered choices (U,V) = (Y,Z) and (Z,Y), define P(u) to be the neighbourhood in X and Q(u) the neighbourhood in V. Let D(u) = |P(u)|. A cut witness α for (21,2) matches P types via its bijection on X. An independent weight witness β for (28,36) matches Q types via its opposite odd bijection. The cut preserves D by incidence, and the weight against 1 is D.

**Gluing lemma.** Suppose that on both odd axes every intersection of a P type and a Q type has the same size as the intersection of its two prescribed images. Then an all-power witness exists.

**Proof.** Choose bijections γ on both odd axes matching these intersections, reserving 1 because both input witnesses fix it. Keep α on X. Since γ(u) and α(u) have the same X neighbourhood, all incidences with X agree. For each y and z we also have

> β(y) ∼ β(z)   ⇔   γ(y) ∼ β(z)   ⇔   γ(y) ∼ γ(z).

The first change uses equality of the two Y points’ neighbourhoods in the target Z. The second uses equality of the two Z points’ neighbourhoods in the target Y. This is why both axes are needed. The left side is equivalent to y ∼ z by β. Proposition 1 now applies. □

---

## 6.1. Recovering a joint distribution

Use P, Q and D from the gluing lemma. On each odd axis separately draw u uniformly, including 1. These functions now define random variables. Conditional independence means that within each fixed D class the joint distribution of P and Q factors into its marginals.

**Theorem 3 (four pairs).** Suppose in G, on both odd axes, P and Q are conditionally independent given D. If G and H admit witnesses for the four pairs below, they admit one all-power witness. No independence assumption on H is required.

> (21,2)       (28,36)       (28,9)       (36,35)

**Proof.** The first cut gives the P types. The odd weight matrix gives Q and the degree D for each point, hence the joint (Q,D) types. For the remaining information take the cut at U. Its row for u consists of precisely the compatible face points (x,v) with x in P(u) and v in Q(u). Two rows coincide if and only if both profiles coincide. Indeed all columns (x,1) and (1,v) exist. Thus row multiplicities give the sizes of the joint (P,Q) types without identifying their marginal labels. This avoids having to separate mixed columns from single odd columns by period.

Write Ent(R) for the entropy of a finite distribution R, using natural logarithms. The four observations determine

> I = Ent(P) + Ent(Q,D) − Ent(D) − Ent(P,Q).

Let N be the axis size. Write N<sub>R</sub> for the count of profile P = R, N<sub>T,d</sub> for Q = T and D = d, and use analogous subscripts for other counts. For d = |R| set

> a(R,T) = N<sub>R,T</sub> / N,       b(R,T) = N<sub>R</sub> N<sub>T,d</sub> / (N N<sub>d</sub>).

Both distributions have mass one, and b is positive wherever a is. Expanding gives the conditional mutual information I = Σ a log(a/b) over positive a. The inequality −log t ≥ 1 − t gives I ≥ 1 − Σ<sub>a positive</sub> b ≥ 0. Equality forces a = b on positive cells and zero remaining mass. Thus vanishing is equivalent to the conditional independence hypothesis and transfers from G to H.

For an exact check define M(R) as the product of c<sup>c</sup> over the nonempty classes of R, where c denotes each class size. Substituting Ent(R) = log N − (log M(R))/N gives the equivalent integer identity

> M(P,Q) M(D) = M(P) M(Q,D).

The cut fixes the counts N<sub>R</sub>. The weight matrix fixes N<sub>T,d</sub> and N<sub>d</sub>. Apply this argument on both Y and Z. The formula for b therefore forces exactly the intersection sizes required by the gluing lemma. □

---

## 7. Products and the role of independence

**Corollary 4.** Theorem 3 applies to every product of finite groups each involving at most two prime divisors, provided the total exponent is 42.

**Proof.** On a uniform odd axis the local coordinates are independent. P depends only on factors involving that prime and 2. Q depends only on factors involving both odd primes. The two sets of factors are disjoint. Independence implies the conditional assertion because D is a function of P. □

**A nonconstant example.** In the product of two symmetric groups of degree three and the nonabelian group of order 21, take the Y points active in just one symmetric factor. The corresponding X degree is four. The choice of active factor gives two P profiles of equal size. In the factor of order 21, the identity sees all of Z while a point of order three sees only 1. Thus both Q profiles occur for each P. The two rows of joint counts are both (2,28), because each active symmetric factor offers two three-cycles and the last factor has fourteen points of order three. Independence determines the table even though neither marginal is constant.

---

## 7.1. When two pairs suffice

**Theorem 5.** On each odd axis of G suppose that for every fixed D either P or Q is constant throughout the degree class. The choice may depend on the axis and degree. Then witnesses for (21,2) and (28,36) against H suffice for all powers.

**Proof.** The first pair identifies P and hence D. The second identifies Q and D together. Thus the constancy on the chosen side transfers to H within each degree class. There is only one row or only one column in its intersection table, so the margins force every entry. Even if a Q type meets several degree classes, its multiplicity in each one is known from the weight matrix. Apply the gluing lemma on both axes. Neither odd cut is needed. □

**An indecomposable family.** Let E and L be nonzero finite vector spaces over the fields of three and seven elements. Take

> G = (E × L) ⋊ (⟨s⟩ × ⟨t⟩),

where s has order two and negates both spaces, while t has order three, fixes E and doubles L. Elements above s square to 1. Above t or its inverse, cubing gives 1 by characteristic three and 1 + 2 + 4 = 0 on L. Above a generator of the complement the sixth power is 1 by geometric summation. The group has exponent 42 and its order has 2-part two. A nontrivial direct decomposition would have a nontrivial odd factor centralising s. But the centraliser is the complement, whose only nontrivial odd subgroup ⟨t⟩ is not normal by translation in L.

Here Z = L, and nonzero translations in L commute with no involution. Thus D determines P on Z. For u = (c,e,t<sup>j</sup>) in Y, commutation with an involution (a,b,s) requires 2c = 0 and (1 − 2<sup>j</sup>)b = 2e. When j = 0 we must have e = 0. The only varying P at a fixed degree occurs for j nonzero and c = 0. There D = 1 + |E| and Q = {1}. Thus the two pairs of Theorem 5 suffice.

For example, when |E| = 3 and |L| = 7, the involution axis has size 22. On Y the identity has degree 22. The 14 points with c = 0 and j nonzero have degree four. The remaining 30 points have degree one and see only the identity on X. In the middle class the involution profile varies while the profile towards Z is fixed. This is where the choice of side in the lemma matters.

---

## 8. When the degree loses the labels

Let B be a nonzero finite vector space over the field of seven elements and F = B ⋊ C<sub>6</sub>, where the involution negates B and an element of order three doubles B. Put b = |B| and r = b + 1.

**Theorem 6 (common support).** For every positive n, the pairs (21,2) and (28,36) suffice against F<sup>n</sup>. Against F<sup>n</sup> × K, where K is any finite group of exponent dividing 21, the three pairs (21,2), (28,36) and (28,9) suffice. The comparison group need only have exponent 42.

**Proof.** In one copy of F the augmented axes have sizes r, 1 + 2b and b. Every nonidentity complement element fixes only the zero vector, so its translates are conjugate by translations. Each active Y point commutes with just one involution, and an active Z point commutes with none. No active Y and Z points commute with each other.

Call the set of active F coordinates of an odd point its support, ignoring K. For y and z write S and T for their supports. By multiplication of the local counts,

> |X| = r<sup>n</sup>,     D(y) = |X| (2/r)<sup>|S|</sup>,     D(z) = |X| (1/r)<sup>|T|</sup>.
> |X| · |P(y) ∩ P(z)| / (D(y) D(z)) = (r/2)<sup>|S ∩ T|</sup>.

The second identity follows because a shared active coordinate contributes only 1 to the intersection. Call a pair eligible when the ratio is one. Thus eligibility means disjoint support. The cut determines eligibility on labelled odd axes. Independently the weight witness shows that every positive cell w satisfies |X| w = D(y) D(z). This forces every edge in the comparison group to be eligible, regardless of how the two witnesses disagree.

For trivial K all eligible pairs are edges. Both the number eligible and the number of edges transfer. Equality forces the whole odd relation on the cut, proving the two-pair result by Proposition 1.

**Example.** For b = 7 and n = 2 the order is 1,764. At singleton degree the two possible supports give distinct P types and distinct Q types on either axis. Crossing their labels gives zero joint mass despite positive marginals. The degree test in Theorem 3 fails on both axes. The ratio test above still reconstructs the group’s power maps.

---

## 8.1. Restoring the labels with an odd factor

Allow arbitrary K as in Theorem 6. Two points can now have disjoint supports while their K components fail to commute. Transfer the cut from the reference group to the comparison group. This temporarily labels each odd point by its support. The weight witness need not respect these labels.

**Probes.** On either odd axis select points of singleton support whose degree towards the opposite odd axis is maximal among such points. Both conditions are visible in the odd matrix since D determines support size. In the reference group every singleton index has such points, for example those with K component 1.

The number of eligible partners is the same for all singleton points on a given side. The maximum degree attains this upper bound. The cut transfers the bound, and the weight witness transfers the maximum. Thus in both groups each selected point, called a probe, sees all its eligible partners.

**Alignment.** Two opposite probes miss each other precisely when they have the same index. The graph of missing edges between the two probe sets therefore has n nonempty complete bipartite components in the reference group. The weight witness preserves this count. In the comparison group each transported index supplies at most one such component. Hence every index occurs among probes on both sides. Permuting the n identical factors aligns the cut and weight labels on these components.

Every odd point now has a support recoverable from its Q profile. It consists of the indices of the opposite probes it misses. Its P profile also gives the support, since projection of P to a coordinate is proper precisely when that coordinate is active. These two descriptions agree by eligibility and the probe property in both groups.

**The Z axis needs no further test.** Each active coordinate of a Z point admits only the identity on its local X axis. Each inactive one admits the entire local axis. Thus support determines P on Z. This transfers through the cut. After alignment every Q type has a known support, so it lies in a single P type. Its full size is already known from the weight pair.

**The Y axis.** Conditional on S, the profile P depends only on the F coordinates, while Q depends only on S and the independent K coordinate. Consequently

> Ent(P) + Ent(Q) − Ent(S) − Ent(P,Q) = 0.

The first three terms transfer by the aligned labels. Only the cut (28,9) is needed for the last term, by the equal-row argument in Theorem 3. Since S is a function of both profiles, the same divergence proof gives N<sub>R,T</sub> = N<sub>R</sub> N<sub>T</sub> / N<sub>s</sub> within each common support s. Types with different supports are disjoint. Together with the Z counts these are exactly the two tables required by the gluing lemma after alignment. Apply it to the relabelled cut and the original weight matching. □

For b = 7, n = 2 and nonabelian K of order 21 the order is 37,044. Eligible nonedges already occur with both supports empty. This illustrates why the second argument needs more than the total edge count.

---

## 8.2. Matching points by their two degrees

When each face has both edges and nonedges on active points, Theorem B no longer applies. We give three sufficient criteria for G ≡<sub>2</sub> H to imply G ≡<sub>∞</sub> H. Each hypothesis concerns G alone. In Sections 8.2–8.3 all neighbourhoods and degrees exclude the origins unless explicitly stated. Write N<sub>i</sub>(u) for the active neighbours of u of colour i.

**Proposition C (two degrees).** On each axis group active points by the ordered pair of their degrees towards the other two colours. Suppose in each resulting class at least one of the two neighbourhoods is constant. The three weight pairs suffice.

**Proof.** For each pair of axes the weight witness preserves their incidence and both degrees at each endpoint. The degree into the displayed opposite axis follows from the positive cells. The degree into the omitted axis is the entry against 1 minus one. Thus the three witnesses induce the same correspondence of degree classes. Constancy towards either axis transfers by the witness for that relation.

For each class choose the bijection given by the witness towards the side where the neighbourhood may vary, choosing either side if both are constant. On any one relation the resulting endpoint maps therefore differ from its original witness only by replacements within classes constant towards the opposite endpoint. Such replacements preserve the relation even when made at both ends. Restoring the marked origins gives Proposition 1. □

**Proposition D (cell counts).** For active y and z form the triple

> ( |N<sub>2</sub>(y)|,   |N<sub>2</sub>(z)|,   |N<sub>2</sub>(y) ∩ N<sub>2</sub>(z)| ).

If adjacency depends only on this triple, the cut (21,2) and weight (28,36) suffice.

**Proof.** The cut identifies the first two relations on a common X, so it identifies the triple at every position. The weight matrix counts the edges for each triple. At a positive cell the entry minus one gives the last component, and the margins against 1 give the degrees after subtracting one. Each triple therefore has either zero edges or as many edges as positions, in both groups. This forces the third relation on the cut labels and proves the claim. □

---

## 8.3. Recovering disjoint sets of neighbours

**Proposition E.** Among active involutions let B consist of those adjacent to all active Z points. Suppose each member of B sees all active Y points and every active z with an active Y neighbour satisfies N<sub>2</sub>(z) = B.

Consider separately the active X points outside B and the active Y points. On each side retain only points with a nonempty Z neighbourhood. Assume the following on each side.

**(i)** Any two of their Z neighbourhoods are identical or disjoint.

**(ii)** For distinct retained points, equality of their Z neighbourhoods depends only on the number of common active neighbours on the opposite side of the XY relation, counting B when applicable.

Then the three weight pairs and the cuts (21,2) and (28,9) suffice for simultaneous equivalence.

**Proof.** The XY weight identifies the XY relation and both endpoint degrees into Z, hence B and the retained points. The XZ weight identifies B on that relation and the Z degrees into Y. Consequently both initial hypotheses hold in H as well.

We show that the equality rules transfer to the particular XY labelling just chosen. On X the cut (21,2) sees the entire XY and XZ relations together. Hence the rule in (ii) and disjointness in (i) transfer, even if this cut uses a different XY labelling. The rule is expressed solely in terms of the common-neighbour count on XY.

On Y the cut (28,9) fixes the X part of the opposite face and moves precisely the points with active Z component. It therefore sees XY. For a nonempty set T of active Y points, the number of moving columns incident with all of T equals

> (1 + |B|) · | ⋂<sub>y in T</sub> N<sub>7</sub>(y) |.

Indeed any contributing z has exactly B and the marked origin available as its X coordinates, and all these coordinates see T. Applying this formula to singletons and pairs transfers both conditions on Y, including the same equality rule.

Thus the XY weight matching respects both partitions by identical nonempty Z neighbourhoods. Corresponding blocks use equally many Z points by their degrees. Their Z sets are disjoint even across the two sides by the initial hypothesis. Match these sets separately and then the unused Z points. All active Z points also see B. This completes the graph isomorphism. □


---

## 9. A complete comparison below order 336

**Theorem 7 (computer-assisted).** For groups of equal order at most 335 and exponent 42, the four counts of solutions of x<sup>d</sup> = 1 for d = 2, 3, 6, 7 determine the simultaneous power system. Hence individual, pairwise and simultaneous equivalence coincide in this range. Among 74 isomorphism types exactly three unordered pairs of distinct types are simultaneously equivalent. All three occur at order 294.

**Proof.** Appendix A constructs a covering list. Each count is the number of fixed points of power d + 1 and is therefore an individual invariant. For each pair (s,t) in Theorem 2, count the sizes of the nonempty fibres of the map g ↦ (g<sup>s</sup>,g<sup>t</sup>). A witness induces a bijection on the occupied output pairs preserving each size. A different histogram therefore rules out a witness.

For every comparison that survives all nine histograms, the program matches graph classes preserving colour, size and adjacency, backtracking as needed. It lifts this matching as in Proposition 1 and checks the resulting permutation directly at every point for every residue. Equal histograms alone never certify acceptance. The counts returned by census.py are as follows.

> Order     Models     Pairs     Rejected     Verified
>    42          6        15           15          0
>    84          9        36           36          0
>   126         10        45           45          0
>   168         13        78           78          0
>   252         19       171          171          0
>   294         17       136          133          3

Nonisomorphic groups can easily share all power maps. For groups of equal order and the same prime exponent, pair the nontrivial cyclic subgroups arbitrarily and match their generators equivariantly. Here we determine precisely what is retained in a mixed-prime family.

The three successful comparisons have normal translation group of order 49 and cyclic complement. Write an action by its unordered pair of eigenvalue exponents modulo six relative to the primitive scalar 3 in the field of seven elements. The matches are

> (1,1) with (1,5)          (1,2) with (1,4)          (2,2) with (2,4).

An isomorphism preserves the unique Sylow 7-subgroup and induces a generator change on the quotient. It must therefore preserve the exponent pair up to permutation and simultaneous negation. None of these matches does. All other comparisons fail a necessary condition for isomorphism. This also proves that the covering list contains no duplicate group types.

On every comparison, agreement of the four counts coincides with agreement of the nine histograms and with agreement of the graph class sizes labelled by colour and degrees. The three verified bijections therefore prove the claim about individual maps. □

---

## 9.1. Cyclic complements in arbitrary dimension

**Proposition 8.** Let G = V ⋊ C<sub>6</sub> and H = W ⋊ C<sub>6</sub> for positive-dimensional vector spaces over the field of seven elements. Within this family the following are equivalent.

> (i) Chosen complement generators have equal multisets of eigenvalue orders.
> (ii) The numbers of elements of each order agree.
> (iii) G ≡<sub>∞</sub> H.

**Proof.** The polynomial t<sup>6</sup> − 1 splits with simple roots, so choose diagonal coordinates. Write λ for an eigenvalue. Let m(d) count the coordinates moved by a complement element of order d for d = 2, 3, 6. An element of order d must project to one of the φ(d) elements of order d since the kernel is a 7-group. Summing the geometric series shows that it can have arbitrary entries on moved coordinates and only zero elsewhere. Thus there are φ(d) 7<sup>m(d)</sup> such elements. The group size fixes m, and the multiplicities for orders 1, 2, 3, 6 respectively are

> m − m(6),     m(6) − m(3),     m(6) − m(2),     m(2) + m(3) − m(6).

An all-power witness preserves orders. Write c for the chosen complement generator. For the converse align coordinates by eigenvalue order.

**Primary points.** Take an active point of order two or three. It projects to c<sup>j</sup> of the same order, because the translation group has order a power of seven. Write its translation entry on this coordinate as u. If λ<sup>j</sup> = 1, its order forces u = 0. Otherwise the geometric sum vanishes and u is arbitrary. In the latter case encode it by the centre

> a = u / (1 − λ<sup>j</sup>).

This is the unique fixed point of the affine map on the coordinate. Thus a primary point is specified by its projection and a centre on each coordinate moved by that projection. Points of order seven are precisely the nonidentity translations.

**Incidence.** On each coordinate an involution and an order-three point commute automatically if at least one acts trivially there. If both move it, they commute exactly when their centres agree. Indeed commuting maps preserve each other’s unique fixed point, and maps with a common centre become commuting scalars after translation. A translation commutes with a primary point of order two or three exactly when its entries vanish on all coordinates moved by that point.

Changing an eigenvalue without changing its order preserves the set of moved coordinates for every j. Keep projections, centres and translations unchanged in the new description. All three incidences are preserved. Proposition 1 yields an all-power witness. □

---

## 9.2. Counting group types in a power class

Problem 6.3 of [1] asks which nonisomorphic groups admit a common bijection for all powers. Proposition 8 gives a criterion within one family. The element-order criterion also follows from the more general coprime cyclic-complement result in [2, Theorem C]. We now count the group types and exhibit directly indecomposable examples.

**Corollary 8.1.** Within the family of Proposition 8 fix the multiplicities of the eigenvalue orders. Write a and b for the multiplicities of orders three and six. The number of group isomorphism types in this power class within the family is

> ((a + 1)(b + 1) + ε) / 2,

where ε is one if a and b are both even and zero otherwise.

**Proof.** The unique Sylow 7-subgroup is characteristic. An isomorphism acts linearly there and induces either identity or inversion on the quotient of order six. Changing a lift by a translation has no effect on conjugation on the abelian kernel. Hence the eigenvalue multiset is determined up to simultaneous inversion. Conversely a linear change of eigenbasis together with the indicated quotient map gives an isomorphism whenever these multisets match.

Orders one and two each give a single eigenvalue. Each of orders three and six gives an inverse pair. Choose i of the a entries and j of the b entries to use one designated value in their respective pairs. The only remaining identification is

> (i,j) ↔ (a − i,b − j).

There are (a + 1)(b + 1) choices and ε fixed choices, proving the formula. □

**Direct indecomposability.** Use only the primitive sixth roots 3 and 5. In dimension m this yields ⌊m/2⌋ + 1 types in one class. Every element outside V acts on V without nonzero fixed points. If the group were a direct product of two nontrivial factors, some factor would contain an element outside V. The other factor would then meet V trivially. It too would contain an element outside V, so the first would also meet V trivially. Both factors would inject into the quotient of order six, impossible since seven divides the group order. In particular these examples cannot be obtained by taking nontrivial direct products of prime-exponent groups.

---

## 9.3. The SmallGroups comparison

**Theorem 9 (computer-assisted, conditional on the catalogue [11]).** Among finite groups of exponent 42 and order at most 2,000, isomorphism of the functional graphs of squaring is equivalent to simultaneous power equivalence. For groups of equal order in this range it even suffices to compare the two multisets of nonempty fibre sizes for powers 2 and 14 separately.

**Proof.** By Cauchy and Lagrange, the order is a multiple of 42 with no other prime factors. This leaves 19 orders. We run through all 16,580 catalogue entries at those orders and retain 607 of exponent exactly 42. The first six rows of extended.txt reproduce the six group counts and the three positive comparisons of Theorem 7.

**Recognising the square graph.** Squaring permutes the odd-order elements. Each element of even order is a leaf attached to an odd point. On a cycle the order is 1, 3, 7 or 21 and the length is respectively 1, 2, 3 or 6. For each odd point there is a unique odd square root in its cyclic subgroup. All other roots are its products with commuting involutions by primary decomposition. The number of roots is therefore constant on a cycle, since the generated subgroup is constant. The multiset of pairs (odd order, number of roots) determines the graph by dividing each multiplicity by the cycle length. The graph recovers the pairs by the same four distinct lengths.

**Comparison.** GAP counts matches by this description. Independently, the Python check decomposes the actual square map into cycles decorated by predecessor trees. Of 14,089 unordered comparisons of distinct types at equal order, 87 match. Exactly the same pairs match the two separate fibre multisets above. For each we match primary neighbourhood classes by colour, size and incidence, then lift as in Proposition 1. GAP checks bijectivity and directly evaluates both sides of the witness equation on every element for all 42 residues. The reverse implications hold by restriction and preservation of fibre sizes. □

**Where coarser data fail.** The four counts retain 148 pairs. At order 378, catalogue entries 17 and 50 share (10,135,270,7) but have different square graphs. The nine joint fibre histograms retain 88 pairs. The extra pair, entries 154 and 158 at order 1,134, has respectively 84 and 126 fibres of size four for power 14. Matching the nine histograms is strictly weaker than passing the nine tests.

---

## 9.4. The 109 groups with three mixed relations

Among the 607 groups in Section 9.3, Theorem B leaves 109 groups with all three relations mixed. The largest contribution is 41 out of the 84 groups at order 1,764. A normal Sylow 7-subgroup occurs in 106 of the 109. To check normality compare the size of the augmented Z axis with the 7-part of the order. Every Sylow 7-subgroup in this range is elementary abelian and their union is Z. The three exceptions have catalogue indices (1008,885), (1008,887) and (1176,219).

**A simple subcase.** In 45 of the 109 groups the augmented Z axis has size seven. Here the weight (21,28) alone suffices. Its entry at the origins gives |Z|. All six active Z points generate the same subgroup in either group. Thus each X or Y point sees all six or none, according to its entry against the opposite origin. The positive cells already give XY.

**Coverage by structural criteria.** Apply the following tests in order, counting each group at its first success. The hypotheses are checked directly from the coloured graph by mixed.py. For Theorem 3 the script compares integer products of cell and marginal counts within each degree class.

> Theorem 5       75          Theorem 3        2          Proposition C       29
> Proposition D      1          Proposition E       2          Uncovered          0

The last three cases all have order 1,764. Index 135 satisfies the cell criterion. Indices 134 and 137 satisfy Proposition E. In 134 the set B is empty. For the retained involutions the counts of common Y neighbours are zero within a block and two across blocks. For retained Y points the common X counts are zero or seven within a block and one across blocks. In 137 there is one point in B and no retained involutions. The common X counts on Y are one or fifteen within a block and three across blocks.

**Interpretation.** The criteria overlap. For example, Proposition C alone covers 100 groups and Proposition D covers 64. Every mixed group here therefore has a structural reconstruction argument whose hypotheses can be checked on that group alone. This is a coverage result. The square graph already decides every comparison in this census, and the criteria have not been shown to exhaust larger groups.


---

## 10. The least failure of squaring at exponent 42

**Proposition 10.** Two groups of exponent 42 and order 2,058 have isomorphic functional graphs for powers 2 and 14 separately but different cube graphs.

**Proof.** Use the product law of Section 4 with one-dimensional spaces over the field of seven elements and β(a,b) = δab for δ = 0 or 1. Form the semidirect product with a generator t of order three fixing a and doubling b and w. This preserves the law and has order three. Finally take a direct product with a cyclic group of order two.

In the odd factor the elements of order three are exactly (0,b,w)t<sup>j</sup> with j = 1 or 2. Indeed projection onto the a coordinate forces a = 0 and the geometric sum on b and w vanishes. There are 98 such elements. The 342 nonidentity elements of K have order seven and all remaining nonidentity elements have order 21. Thus squaring has the same cycles in both odd factors, and the central involution adds one leaf per cycle vertex.

An element (a,c,z) of K commutes with (0,b,w)t<sup>j</sup> precisely when

> c = 0,                    (2<sup>j</sup> − 1)z = δab.

Each point of order three therefore sees seven points of K. Power 14 kills the binary and septenary coordinates and inverts the ternary one. Its image consists of the identity with 686 preimages and 98 points with 14 preimages each. Inversion pairs the latter into cycles, and all other points are leaves. This determines the functional graph.

Cubing fixes the binary coordinate, kills the ternary one and permutes K by a unit. The fibre over a point of K has size one plus the number of commuting points of order three, since a unit power does not change its centraliser. For δ = 0 all 98 commute with the seven points (a,0,0). For δ = 1 only the identity commutes with all 98, since b varies. Including the two binary choices gives 14 versus 2 targets with 99 cube roots. □

**Corollary 10.1 (computer-assisted, conditional on [11,12]).** The least order of two groups of exponent 42 with isomorphic square graphs but no all-power witness is 2,058.

**Proof.** Theorem 9 excludes orders through 2,000. The only possible intervening order is 2,016 since the order must be a multiple of 42. Appendix B covers that order and verifies all square matches. Proposition 10 supplies the upper bound. □

---

## 11. A control satisfying local congruences

Remove the marked identities. For a set of points of colours other than p, the full set of common p neighbours, if nonempty, has size −1 modulo p. Indeed it comprises the order-p elements of a centraliser C. Cyclic rotation permutes the |C|<sup>p−1</sup> tuples of length p with product 1. The fixed tuples count the identity and elements of order p. All remaining orbits have length p. This includes the empty query and counts original points.

**Construction.** Use 43 indices per colour. Match colours 2 and 3, and 3 and 7, by identical index. Match 2 and 7 by a permutation σ. Compare a 43-cycle with disjoint cycles of lengths 21 and 22. There are no triangles. States are the empty face, singleton points and edges. At each present vertex of colour p choose one of 1, 7, 1 copies respectively and a nonzero coefficient modulo p. A power multiplies the coefficients by its exponent and deletes the coordinates that vanish. There are 1, 14 and 6 decorations per index. Thus each system has

> 1 + 43(1 + 14 + 6 + 14 + 84 + 6) = 5,376 states.

A nonempty query can see at most one index of a given opposite colour, with all its decorations or none. For the empty query multiply those counts by 43, which is 1 modulo each prime. Hence every required local congruence holds. For d = 2, 3, 6, 7, 14, 21 the counts killed by d are 44, 603, 1,248, 259, 560, 4,473 respectively, each divisible by d. This divisibility does not extend to d = 8, which kills only 44 states.

**Why all pairs agree.** For two exponents, an edge matching must respect both singleton endpoints only when the two maps project to opposite endpoints. Such colour pairs join opposite retention patterns, forming a bipartite graph on three colours and hence a forest. Choose an index bijection at each root and transport it along the required matchings. For all remaining colour pairs match edges by the only endpoint required, or arbitrarily if neither is required. Keep copy numbers and coefficients unchanged. Retaining both endpoints changes only coefficients, and deletions now commute with the matching.

The three primary projections together recover the singleton graph. The first graph is connected and the second has two components, since the cycles of σ index the components. Decorations preserve connectivity within each component. No triple witness exists. Yet these are not group examples. A group of this order and exponent would have an elementary abelian Sylow 2-subgroup of order 256, requiring at least 255 involutions. The systems have just 43.

---

## 12. Limits and reproduction

At exponent 42 Theorem A shows that individual witnesses need not combine even in pairs. No comparison in Theorem A passes all nine tests. The implication from pairwise to simultaneous equivalence remains open for groups.

**Power graphs.** The directed power graph records arrows to distinct powers without exponent labels. Its undirected version forgets orientation as well. Cameron and Ghosh [9] study how this graph distinguishes groups, including finite abelian groups. Cameron [10] recovers the directed isomorphism type from the undirected one for finite groups. By [1, Theorem 1.7], ordinary power graph isomorphism already characterises simultaneous power equivalence. Proposition 1 supplies a primary-coordinate model for this known relation. The functional graph in Theorem 9 keeps only the arrow to the square.

**Reproduction.** Use Python 3.10 or later with assertions enabled. Run replay.py for the Python comparisons using the archived GAP outputs, including mixed.py and boundary.py. This checks the manifest but cannot certify the exports or catalogue completeness. For Theorem 9 see extended.md for the GAP export, Python comparison and direct GAP verification. Run small_square.py for Proposition 10 and face.py for the subset inversion in Theorem B.

**Theorem A.** Run separation.py. It computes all powers by multiplication, verifies both bijections on their lists and counts distinct rows for every failing pair for both actions at n = 2, 3 for p = 3 and at n = 2 for p = 7. The optional GAP script identify.g identifies the order-486 groups as SmallGroup(486,103) and SmallGroup(486,236), respectively.

**Theorem 7.** Run census.py. It constructs multiplication tables, checks the identity and bijectivity of left translations, verifies associativity for generators in the first argument, and tests the exponent. The set of first arguments satisfying associativity is closed under products by successive applications of (ab)x = a(bx). The program verifies that its chosen generators reach the whole table. For the exponent it checks the 42nd power and excludes each maximal proper divisor 6, 14 and 21. The final output gives the six rows in Section 9 and the three successful comparisons. Completeness depends on the mathematical enumeration in Appendix A.

**Results 2–6.** nine.py checks the residue assignments. entropy.py checks joint counts and conditional independence by exact arithmetic. degree.py checks the varying table of order 756 and the two-pair criterion of Theorem 5. supports.py checks the support argument on groups of orders 294, 1,764 and 37,044. It independently renames the odd axes and omits the cut at 7.

**Controls.** local_control.py checks the two decorated systems, closing neighbourhood families under intersections. It verifies one witness per ordered retention pattern arising from the 861 pairs. The construction is independent of the retained units. The smaller 117-state control in nine.py lacks the local congruences. The abstract incidence tests in review_check.py are additional stress tests and do not enumerate groups.

---

## Appendix A.1. Coverage of the census

Cauchy's theorem and Lagrange's theorem imply that the order is a multiple of 42 with no prime outside 2, 3 and 7. Below 336 this leaves exactly 42, 84, 126, 168, 252 and 294. The Sylow subgroups here are elementary abelian. This follows from exponent two at 2 and the order bound of a prime squared on each odd Sylow subgroup.

We give details of two standard arguments used below.

**Splitting.** A normal elementary abelian subgroup V of index coprime to its order has a complement. For quotient Q take a section fixing the identity and let c(g,h) in V be its additive factor set, so the product of lifts is c(g,h) times the lift of gh. Associativity gives c(g,h) + c(gh,k) = g c(h,k) + c(g,hk) for the conjugation action. Averaging over k in Q is allowed since its order is invertible on V. With b(g) the average of c(g,k) this gives c(g,h) = b(g) + g b(h) − b(gh). Correcting the lifts on the left by −b(g) gives a homomorphic section.
**Transfer.** A self-normalising elementary abelian Sylow subgroup P has a normal complement. Use representatives t of the left cosets tP and write gt = t' u(g,t). The product of the u(g,t) in P is a homomorphism by the permutation of the cosets. For x in P each orbit of length p contributes 1 since x has order dividing p. Each fixed coset contributes x itself. Indeed if y is the conjugate of x by t (meaning the conjugate obtained as t inverse times x times t) in P, both P and the conjugate of P by t are Sylow subgroups of the centraliser of y. Conjugating one onto the other within this centraliser gives a normaliser element carrying x to y, so x = y. The transfer on P raises to the index of P, an automorphism. Its kernel is the desired complement.

---

## A.2. A normal Sylow subgroup of order seven

Sylow counting forces normality except possibly at 168 and 252. At 252 the alternative is 36 Sylow subgroups of order seven. Each would be self-normalising. Transfer would give a normal complement of order 36. An element of order seven normalises a Sylow 3-subgroup of that complement, since there are at most four. It centralises it since GL(2,3) has order 48, contradicting self-normalisation.

With a normal cyclic Sylow 7-subgroup we have a semidirect product by a complement Q of order 2<sup>a</sup> times 3<sup>b</sup>. The pairs (a,b) are (1,1), (2,1), (1,2), (3,1), (2,2). The action is a character into the units modulo seven.

**Normal Sylow 3-subgroup in Q.** Split Q over that subgroup. The binary complement acts on the ternary vector space by simultaneously diagonalizable involutions. Record b sign characters with repetition on the binary space and an additional distinguished sign for its action on the cyclic group of order seven. Changing binary basis acts by the full linear group on the dual space. A character of the ternary subgroup into the order-three units must vanish on all nontrivial sign spaces. On the trivial space a change of basis reduces it to zero or the first coordinate. Use doubling for the latter.

For b = 1 the trivial sign gives four choices (zero or nonzero for each character). A nonzero sign gives two choices for the distinguished sign when a = 1, otherwise three (zero, equal, independent). For b = 2 the two trivial signs give four choices. One nontrivial sign gives twice the previous two or three, and two equal nontrivial signs give two or three. Two independent signs require a = 2 and give three choices (zero, either sign, their sum). This gives 6, 7, 10, 7, 16 diagonal models in the order listed.

**Four Sylow 3-subgroups in Q.** The action on them is transitive with kernel in a normaliser. Its image has order divisible by three, since otherwise the kernel would contain a normal Sylow 3-subgroup (the normaliser has order |Q|/4 and its Sylow 3-subgroup is normal). The image in the symmetric group of degree four therefore has order 12 or 24. Order 24 is excluded by the exponent. The image is the alternating group A<sub>4</sub>. For Q of order 12 we have A<sub>4</sub> itself. For Q of order 24 the inverse image of the Klein four is elementary abelian of order eight, with order-three action splitting as a fixed line and the irreducible plane. This gives A<sub>4</sub> times C<sub>2</sub>. For Q of order 36 the kernel has order three and is central since A<sub>4</sub> has no quotient of order two. The inverse image of the Klein four is then the product of the central kernel and a unique Sylow 2-subgroup. Splitting over that normal binary plane gives an action of the elementary abelian group of order nine through a cyclic group of order three. This gives A<sub>4</sub> times C<sub>3</sub>.

The character on A<sub>4</sub> factors through its cyclic abelianisation. Inversion there is induced by an odd permutation. The possible extra C<sub>2</sub> has a free choice of sign. When the extra C<sub>3</sub> acts nontrivially, normalise its generator and absorb any contribution of A<sub>4</sub> by the automorphism multiplying the extra coordinate by a homomorphism from A<sub>4</sub>. This explains the skipped parameter in the A<sub>4</sub> case.

---

## A.3. The exceptional order 168

Here the number of Sylow 7-subgroups may be eight. We show solvability without a simple-group classification. A simple group in this case could have 1, 3, 7 or 21 Sylow 2-subgroups. The first two are impossible by normality or the permutation action, and 21 is excluded by transfer. For seven, simplicity would embed the group into the alternating group on seven letters. An elementary abelian group of order eight cannot act faithfully there. Its nontrivial orbits have size two or four. Each orbit contributes at most one or two independent binary dimensions respectively since a transitive abelian action is regular modulo its kernel. To reach three dimensions requires three pairs or a four and a pair. In either case the image on these orbits must be the full product and contains a single transposition.

Every group of order properly dividing 168 is solvable. A proper divisor involving all three primes is 42 or 84, with normal Sylow 7-subgroup. For divisors involving 7 and just one other prime use Sylow counting. The only exception to forced normality of a Sylow subgroup of order seven is 56 with eight such subgroups, where 48 nonidentity elements of order seven leave room for a unique Sylow 2-subgroup. For divisors of 24 with a factor three use a normal Sylow 3-subgroup or the action on four such subgroups, with kernel of order at most two. Prime-power groups are solvable. This proves solvability.

Take a minimal nontrivial normal subgroup, elementary abelian by solvability. It cannot have order seven. If its order is two or four, the order-seven action is trivial and the quotient has normal Sylow 7-subgroup. Its preimage then has a unique Sylow 7-subgroup, impossible. If the minimal subgroup has order three, the quotient of order 56 must still have eight Sylow 7-subgroups, since a normal one lifts to a normal subgroup of order 21 with a unique Sylow 7-subgroup. The quotient has a normal Sylow 2-subgroup by counting. Its order-seven subgroup acts nontrivially on this binary space of dimension three, hence irreducibly since dimensions one and two admit no factor seven in their linear group orders. The commutators therefore generate the binary space, so the quotient has no quotient of order two. Thus the minimal ternary subgroup is central. The preimage of the binary space is a direct product with this central subgroup and has a unique Sylow 2-subgroup. In all cases a normal elementary abelian subgroup of order eight results.

---

## A.4. Completing the list

**Order 168, continued.** Split over the normal binary space of order eight. The complement of order 21 acts by a nontrivial order-seven matrix and a normalising element of order dividing three. Identify the module with the field of eight elements using irreducibility. After changing the generator of order seven its action is multiplication by a primitive element. Its centraliser consists of the seven nonzero scalar multiplications, as any commuting linear map is determined by the image of 1. Normalising conjugations act by field automorphisms because they preserve the algebra generated by the multiplication operator. Thus the order-three action is trivial or, after inversion and a scalar basis change, squaring. Indeed a scalar times squaring is conjugate to squaring. These are the two Singer models.

**Order 294.** The Sylow subgroup of order 49 is normal, so split over the two-dimensional translation module over the field of seven elements. The complement of order six is cyclic or S<sub>3</sub>. In the cyclic case diagonalise a generator. Record two exponents of the primitive scalar 3 modulo seven, i.e. exponents taken modulo six. Sort and identify simultaneous inversion. This yields 13 models. In the S<sub>3</sub> case diagonalise a three-cycle. A transposition interchanges the two nontrivial eigenspaces. If both are absent the transposition has three possible eigenvalue multisets. Otherwise take a vector and its transposed image as basis for the two eigenlines. This gives the fourth model. The code writes the cyclic coordinate as 4i + 3j modulo six for residues i modulo three and j modulo two.

The counts by construction are 6, 7, 10, 7 and 16 diagonal models in increasing order through 252. The alternating quotients contribute 2, 4 and 3 at orders 84, 168 and 252. The two exceptional models complete order 168. Together with the 17 models at order 294 this gives 74.

---

## Appendix B.1. Covering order 2,016

The GAP installation in [11] has no direct SmallGroups catalogue at this order. We prove that two lists of extensions cover all groups G of order 2,016 = 32 · 9 · 7 and exponent 42. These lists can contain repetitions. All Sylow subgroups are elementary abelian by their orders and the exponent.

**Solvability.** If G is insoluble, the last nontrivial term of its derived series is a nontrivial perfect group whose order divides 2,016 and whose exponent divides 42. For each divisor greater than one, complements.g checks the perfect group catalogue [12]. The only entries occur at orders 168, 336 and 504, one each, with respective exponents 84, 168 and 126. This excludes such a term.

**Normal case.** Let S be a Sylow 7-subgroup. If normal, it has a complement by Appendix A.1. The averaging argument there requires only an elementary abelian kernel of order coprime to its index, here seven and 288. Its complement Q has order 288 and exponent six. The action is an arbitrary homomorphism from Q to the units modulo seven.

**Nonnormal case.** Write D and J for the largest normal 2- and 3-subgroups. Their product Fit is abelian since the two normal subgroups commute and the Sylow subgroups are abelian. Every normal nilpotent subgroup lies in Fit, since its Sylow subgroups are characteristic in it and S is not normal. We claim that the centraliser of Fit is Fit. Otherwise in the quotient by Fit choose a minimal nontrivial normal subgroup inside the centraliser modulo Fit. It is abelian by solvability. Its preimage has commutator subgroup inside Fit and centralises Fit, so is nilpotent, a contradiction.

It follows that S acts nontrivially on D since the automorphism group of J has order dividing 48. A nontrivial irreducible binary representation of a group of order seven has dimension three. Indeed the six nontrivial seventh roots in the field of eight elements form two orbits of size three under squaring. The polynomial of seventh roots has no repeated roots. Thus D has dimension three, four or five, and the image E of the operator g − 1 on D for a generator g of S has dimension exactly three.

---

## B.2. The second list and its verification

The quotient by D has order 252, 126 or 63. At 252 the transfer argument of Appendix A.2 applies unchanged, since it uses only that order and the exponent bound inherited by the quotient. At 126 and 63 Sylow counting suffices. Thus the Sylow 7-subgroup of the quotient is normal. Hence DS is normal. Conjugating S inside DS does not change E because D is abelian. Thus E is normal in G. In DS the subgroup D is the product of E and the fixed space of S. Every conjugate of S in G is conjugate to S inside DS by Sylow conjugacy, hence by an element of E alone. Consequently

> G = E ⋊ N<sub>G</sub>(S).

Indeed an element of E normalising S centralises it, since the commutators lie in both E and S. There are no nonzero fixed vectors on E. The normaliser has order 252 and is S ⋊ Q for a complement Q of order 36 and exponent six.

**Actions.** Identify E with the additive field of eight elements. Choose a generator of S acting by multiplication by a prescribed primitive element α, which is possible by changing generator. Any binary linear map normalising this scalar group conjugates multiplication by α to multiplication by a root of its minimal polynomial. Thus the only possible powers are 1, 2 and 4. After composing with an inverse field automorphism the map commutes with α and hence is scalar multiplication. The image of Q in this normaliser of order 21 has order one or three, so by scalar conjugation we can take it inside the group generated by squaring. Indeed the scalar subgroup together with this order-three group generates the normaliser. The action is therefore given by one homomorphism Q → C<sub>3</sub>, also specifying the conjugation action on S.

**Calculation.** SmallGrp gives nine possible Q at 288 and five at 36. For each prime ℓ needed, enumerate maps to C<sub>ℓ</sub> including zero, retaining every target generator choice. The count equals the ℓ-part of the abelianisation since Q has exponent six. In the normal case combine the two characters independently. This gives 586 normal and 23 nonnormal models. These are parameter choices, with no removal of isomorphic duplicates.

The 609 models yield 54 distinct square graph signatures by the cycle algorithm of Section 9.3. This counts functional graph types and does not give the number of group isomorphism types. For each signature keep one representative. For all 555 other models, boundary.py constructs a permutation to its representative and verifies every element at all 42 powers by the extension law. GAP checks the local powers separately using affine permutations. See boundary.md for reproduction. □

---

## References and companion material

[1] A. Fernandes, C. Qureshi, L. Reis and S. Ribas. On a class of combinatorial group invariants. arXiv:2609.20516 (2026), Theorem 1.7 and Section 6.

[2] Math Experiments 004. Two groups of order 288 with isomorphic power-map digraphs but no simultaneous power-preserving bijection. experiments/004/note.tex.

[3] L. Lovász. Operations with structures. Acta Mathematica Academiae Scientiarum Hungaricae 18 (1967), 321–328.

[4] Math Experiments 010. NOTE.md, nine.md, mixing.md, entropy.md and supports.md.

[5] Math Experiments 010. cycles.md, branches.md, branch-check.md, path-recovery.md, triangles.md and anchors.md. These notes specify the external classification inputs.

[6] M. Larson. Power maps in finite groups. Integers 19 (2019), A58. arXiv:1707.06696.

[7] The Omega Institute. Finite groups with separately isomorphic power maps and no simultaneous power bijection. Theorem 1.3 and Section 5. GitHub, the-omega-institute/trureturing-source-theories, revision e3db527f1025.

[8] yachi. Lean Playground, PowerDigraphs. SmallGroup(288,610) and SmallGroup(288,621). GitHub, yachi/lean-playground, revision fa9f1abf44db.

[9] P. J. Cameron and S. Ghosh. The power graph of a finite group. Discrete Mathematics 311 (2011), 1220–1222. doi:10.1016/j.disc.2010.02.011.

[10] P. J. Cameron. The power graph of a finite group II. Journal of Group Theory 13 (2010), 779–783. doi:10.1515/jgt.2010.023.

[11] The GAP Group. GAP 4.16.1, with the SmallGrp 1.7.0 catalogue. See gap-system.org and gap-packages.github.io/smallgrp/.

[12] GAP package PerfGrp 1.0.0. Library of Finite Perfect Groups. gap-packages.github.io/perfgrp/.

## Provenance and review status

The criteria in Sections 8.2–8.3 and the order-2,016 reduction await independent expert review. Source links and questions for referees are in referee.md.

### Repository · github.com/andebians/math-experiments · experiments/010
