# Experiment 011 · Counting bijections on the whole group

Working addendum to [the manuscript](https://github.com/andebians/math-experiments/blob/main/experiments/011/note.tex). The formula counts permutations of the whole group. The general counting identity and a stronger abundance bound have Lean proofs. The closed evaluation for the marker geometry is proved in [ClosedCount.lean](ClosedCount.lean). No external priority claim is made.

## Result

For the groups of the draft take a prime q ≥ 7, a finite field of size Q and characteristic p with q dividing Q−1, and marker sets D,E of size m with 3 ≤ m < q. Write n = 2q+m. Count actual bijections between the two underlying groups, without quotienting by automorphisms. Let

$$A(D,E)=2q\,\#\{(a,c)\in\mathbb F_q^\times\times\mathbb F_q:aD+c=E\}.$$

Use a multiset of line sizes with q repeated twice, m once, 3 repeated qm times and 2 repeated q(q−m) times. Merge equal sizes by adding their multiplicities, especially when m = 3. Denote this multiset by L. For each occurrence of s in L put

$$u_s=Q^s-1-s(Q-1),\qquad w_s=(q-1)Q^{n-s}.$$

Define the multisets of positive class sizes

$$X=\{Q-1\text{ repeated }n\text{ times}\}\uplus\{u_s:s\in L\}\uplus
\left\{Q^n-1-n(Q-1)-\sum_{s\in L}u_s\right\},$$

$$Y=\{w_s:s\in L\}\uplus\{(q-2)(q-1)Q^n\}.$$

Write $J(d,N)=d^{N/d}(N/d)!$ and set

$$W(i,j)=A(D,E)\prod_{N\in X}J(i,N)\prod_{N\in Y}J(j,N).$$

**Claim.** The number of bijections respecting the p-th and q-th powers is $W(\operatorname{ord}_p(q),\operatorname{ord}_q(p))$. The number respecting all integer powers is $W(p-1,q-1)$. The formulas include zero when D and E are inequivalent.

## Proof

In any group of exponent pq, the identity is the unique common fixed point of the two powers. The two nonidentity fibres over it are the elements of order p and order q. Join a pair across the sides precisely when they commute. Every mixed element is uniquely the product xy of its commuting primary parts. Both parts are recovered by iterating the given maps, since $q^{p-1}$ is 1 modulo p and 0 modulo q, and conversely for $p^{q-1}$. Thus a pair witness restricts to a side-preserving graph isomorphism. Its value on xy is forced to be the product of the images of x and y.

Conversely any such graph isomorphism respecting q-th powers on the p-side and p-th powers on the q-side extends uniquely by this product rule and by fixing 1. This is bijective by applying the same rule to its inverse. Taking powers of commuting elements proves the two identities. For all powers the analogous criterion requires the full unit groups on both sides, since multiples of the side prime act by the constant identity map.

Group each side into classes with equal neighbourhood. The nonzero vectors supported at a single point give one class of size Q−1 per point. Any support of size at least two belongs to at most one projective line. Each nonempty line contains at least two selected points and contributes one class of size $u_s$ comprising all its supports of size at least two. All other supports form a single isolated class on the left. This class exists since the selected points are not collinear. On the right all lifts over the nonzero normals of one nonempty line form a class of size $w_s$. Empty lines merge into one isolated class. These are exactly X and Y. Distinct point classes are separated by lines, and each singleton point sees more than one line.

The resulting quotient graph remembers the points as maximal left neighbourhoods. Each nonempty right class is specified by its point set. Each nonisolated left class other than a point is determined by its unique right neighbour. The isolated classes are unique on their respective sides. Hence quotient isomorphisms are precisely incidence isomorphisms. The two long rows are intrinsic. With their order fixed, the transversal equations give $g(j)=aj+b$, $f(i)=ai+b-c$, $h(d)=ad+c$. These follow by subtracting the equations at two distinct markers and iterating the resulting nonzero additive step. Conversely the formulas preserve the transversal triples, every two-point transversal and the marker row. They therefore preserve the whole incidence system. Exchanging the rows changes E to −E, with the same number of affine maps. This gives exactly A(D,E). Each quotient match preserves the class sizes, including at m = 3.

On a class of elements of order r the units modulo r act freely by powers and preserve the neighbourhood because generators have the same centralizer. The subgroup of order d therefore has N/d free orbits on a class of size N. An equivariant bijection permutes the orbits and chooses one image of a representative in each target orbit. This gives J(d,N). Choices on different classes are independent because each bipartite block is complete or empty. Multiplication proves both formulas.

## A quantitative distinction between existence and abundance

Fix q = 7, m = 3, Q = 8, and D = E. Let R be the fraction of uniformly sampled pair witnesses that respect all powers. On the left both periods are 1. On the right they are 3 and 6. For a class of size 6k,

$$\frac{J(3,6k)}{J(6,6k)}=(3/2)^k\frac{(2k)!}{k!}\ge 3^k.$$

The two long rows alone have k = $8^{17-7}=2^{30}$ each. Consequently

$$0<R\le 3^{-2^{31}}.$$

The same argument gives $R\le 3^{-2Q^{10}}$ for every Q = $8^d$, d ≥ 1, with q and m fixed. Thus even when a group is compared with itself, almost all pair witnesses in this sequence fail to respect all powers. This does not contradict Experiment 014, whose conclusion allows a different bijection.

For D = {0,1,2} and E = {0,1,3} in the field of seven elements, the respective self-incidence factors are 28 and 42. Their class-size multisets agree. The two groups therefore have numbers of self-witnesses in ratio 2:3 under either requirement, although no pair witness exists between them.

## Formal proof and stronger bound

[GraphCount.lean](GraphCount.lean) proves an exact counting reduction for any two groups killed by $pq$ with $p,q$ coprime. The set $S$ of integer exponents must contain both. The two sides in Lean include the identity, flagged separately. The pair $(x^q,x^p)$ determines $x$ by Bézout, and its possible values are precisely the commuting pairs on these sides.

[QuotientCount.lean](QuotientCount.lean) counts the fibres over distinct realized neighbourhood assignments. A signature records the target neighbourhood and identity flag of each source vertex on both sides. Fix a witness in a fibre. Composing it with two independent internal permutations of the target sides parametrizes that fibre bijectively. [ClassProduct.lean](ClassProduct.lean) splits each internal permutation into independently chosen maps on the flagged classes when the side primes are prime.

[PowerOrbits.lean](PowerOrbits.lean), theorem `GraphCount.witnesses`, then gives the full product with $J$ for actual class cardinalities. It uses [FreeCount.lean](FreeCount.lean) and [OrbitCounts.lean](OrbitCounts.lean). The unit subgroup is generated by the nonzero residues of $S$. Theorems `pairUnits` and `allUnits` give its size for the two cases. Identity classes contribute one. [RowCount.lean](RowCount.lean) proves that the normalized transversal equations with an orientation bit have exactly $A(D,E)$ solutions. [SignatureCount.lean](SignatureCount.lean) establishes the bijection between realized signatures and oriented solutions. [MarkerFibres.lean](MarkerFibres.lean) computes the two fibre sizes. [WholeCount.lean](WholeCount.lean) gives the exact product over support and normal profiles. The computations in [LeftCount.lean](LeftCount.lean), [RightCount.lean](RightCount.lean) and [LineSizes.lean](LineSizes.lean) compress these profiles into the lists $X,Y$.

For self-witnesses with $q=7$, characteristic two and the faithful diagonal action, [Abundance.lean](Abundance.lean) proves directly that

$$|\mathrm{All}|\,3^{Q^{14+|D|}}\le |\mathrm{Pair}|.$$

The normal $(1,2,0)$ vanishes on no selected column. Its kernel conjugates are distinct, giving $Q^{14+|D|}$ elements $r$ of order seven with first normal coordinate one. For each such $r$, choose independently an exponent from $1,9,81$ on the elements $x$ for which one of $x^2,x^4,x^8$ equals $r$. The first normal coordinate separates these choices. The resulting permutation commutes with the second and seventh powers. The element $r^6$ is unchanged, so after composition with an all-power map its image recovers that map's value on $r$. This determines the choice at $r$, and undoing all choices recovers the entire map. [Twists.lean](Twists.lean) formalizes this injection.

For three markers, the identity supplies positivity and `MarkerColumns.fraction` proves the original estimate by cross multiplication. The stronger exponent at $Q=8$ is $8^{17}=2^{51}$.

## Checks and limits

[check_witnesses.py](check_witnesses.py) enumerates all nonempty supports and all nonzero normals for the two marker sets with Q = 8 and Q = 29. It compares the resulting class multisets with the formulas and checks the stabilizer sizes. It also exhausts single-class permutation examples and full maps on two groups of order six. The full groups of order $2^{51}7^3$ were not enumerated. [AffineIso.lean](AffineIso.lean) proves the reverse implication from affine equivalence to group isomorphism for the given actions, independently of this counting argument.
The manuscript derives the leading terms by Stirling’s formula. [check_asymptotic.py](check_asymptotic.py) evaluates the log factorials numerically for four admissible fields in characteristic two.

## Draft 6 verification

The identity on each axis is separated by its order. The flag and fibre sums give the complete distributions in [DegreeFormula.lean](DegreeFormula.lean), including cases where distinct line types have equal size. The formulas depend on the marker set only through its cardinality. [Individual.lean](Individual.lean) removes the histogram hypotheses for the given diagonal actions.

[LogJ.lean](LogJ.lean) allows nonmultiples of the orbit order and includes zero-size classes. [LogXY.lean](LogXY.lean) replaces the residual left mass by the full kernel size and charges the difference to the same error budget as the smaller factors. For q > m ≥ 3 the constant in the paper is the expansion of the definition of budget. [Expansion.lean](Expansion.lean) subtracts two such bounds. [Growth.lean](Growth.lean) divides by the kernel size times log Q and compares with the order of the group times its logarithm. The formal big-O and Θ statements hold over natural Q tending to infinity. Restriction to admissible field sizes and cancellation of the positive transporter factor are used in the manuscript.
