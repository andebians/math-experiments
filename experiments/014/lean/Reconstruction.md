# Experiment 014 · Reconstruction from two powers

## Statement and proof status

Let G = A ⋊ B and H = A′ ⋊ B′ be finite split extensions with abelian factors, |A| = |A′| = m, |B| = |B′| = n and gcd(m,n) = 1. Let U and V be the products of the distinct prime factors of m and n respectively, with empty product 1. Suppose a single bijection f from G to H commutes with the U and V power maps. Then there exists a bijection commuting with every integer power. It need not be f.

This is a written proof. The source files alongside it formalize the extraction of colours, the normal form, the final construction and a separate bounded test. The edge multiplicity in Step 3 is formalized. The abstract passage from all rooted test counts to the coloured parent isomorphism now has a Lean proof in [TreeRecovery.lean](TreeRecovery.lean). [Complement.lean](Complement.lean) proves the bounded test implication through primary separation and Step 5 for primary products with common colours. See [BoundedTrees.md](BoundedTrees.md). The passage from individual lifts to the required whole-tree counts, the identification of the original complements and fixed groups with these product data, and the construction of γ in Step 6 still require written arguments. The proof uses only finite trees and finite abelian group theory. The factors are written multiplicatively as in Lean.

## 1. Coordinates and powers

Write b(u) for the action on A and put δ_b(u) = u/b(u), F_b = ker δ_b. Since A is abelian, δ_b is a homomorphism. If c = δ_b(u) is fixed by b, then (c,b) is conjugate to (1,b) by (u,1). Raising to n gives cⁿ = 1 because c commutes with b. Also cᵐ = 1, so c = 1. Thus δ_b is injective on its image and hence surjective there by finiteness. For any a choose z in the image with δ_b(z) = δ_b(a). Then a = zc with c fixed by b. Trivial intersection proves uniqueness of z and c.

Consequently every element is represented by

$$[b,u,c]=(δ_b(u)c,b),\qquad c\in F_b,\quad u\in A/F_b.$$

Here u denotes any representative. Two representatives give the same element precisely when their b and c agree and their quotient lies in F_b. Conjugating (c,b) proves

$$[b,u,c]^t=[b^t,u,c^t]\qquad (t\in\mathbb Z).$$

The coset on the right is taken modulo the larger subgroup F_{b^t}. This covers negative powers and zero. See Reconstruction.coordinates, Reconstruction.descends and Reconstruction.powers.

## 2. Intrinsic information from f

Put a = U^m and b₀ = V^n. Prime factorization gives m | a and n | b₀. Also gcd(a,b₀) = 1. The corresponding power maps are iterates of the given maps. Their composition is constant at 1 since mn kills the group, so f(1) = 1. The a-torsion equals the m-torsion because gcd(a,n) = 1. The analogous assertion holds for b₀ and n.

The m-torsion is exactly A by projection to B. In the coordinates above the n-torsion Y consists of [b,u,1], since cⁿ = 1 forces c = 1. For x in A and y in Y, commutation is equivalent to the existence of z with z^{b₀} = x and z^a = y. Indeed choose i,j with i b₀ + j a = 1 and take z = x^i y^j. Conversely powers of one element commute. The bijection therefore induces α from A to A′ commuting with U and an isomorphism of the V-power systems on Y and Y′ carrying the colour of [b,u,1], namely its centralizer F_b in A, to α(F_b). In particular α(1) = 1. See Primary.recover and Primary.colors.

In what follows, identify target colours with subsets of A by α⁻¹. No additivity of α is used.

## 3. Remove coset multiplicities

For any finite rooted tree directed towards its root, map the root to 1 and impose the V-power equation along every edge. Prescribe one exact colour X_i at each vertex. Allow repetitions, loops at the image root and nonroot vertices mapping to 1. The numbers of such maps into Y and Y′ agree by Step 2.

Project to the corresponding maps into B. An edge i → j has F_{b_i} contained in F_{b_j}. By Reconstruction.edgeCount in Fibres.lean, above a specified parent coset exactly |X_j|/|X_i| child cosets project to it. The root has a unique coset. The number of lifts is the product of these ratios over the edges by choosing children after parents. An impossible inclusion or root colour forces zero maps on both sides. Otherwise this common factor is positive and can be cancelled. All exact-colour counts in B and B′ therefore agree.

## 4. Separate primes and recover rooted trees

Sum over exact colours imposing only S_i ⊆ F_{b_i} for specified subsets S_i of A. These constraints are membership in the pointwise stabilizers of S_i. Together with the edge and root equations they define a subgroup of the direct power of B indexed by the vertices. The identity tuple belongs to it. Its r-primary subgroup consists exactly of the tuples with entries in B_r, the Sylow r-subgroup. Thus the r-part of the common count gives equality of the constrained counts in B_r and B′_r for each r dividing n. Inclusion-exclusion restores exact colours by forbidding, independently at each vertex, each element outside X_i.

The map x ↦ x^V is nilpotent towards 1 on B_r. Discard its root loop. To count maps that never send a nonroot to 1, apply inclusion-exclusion to the nonroots. Forcing a set of vertices to 1 forces all ancestors to 1. Inconsistent colours give zero. Otherwise contract that rooted subtree to a single root of colour A, leaving a count already known. The resulting loop-free map counts agree.

Such maps preserve depth. Partition the vertices of a source by equal image. Each block has a common depth and colour, and the parents of its members lie in one block. Conversely a partition satisfying these conditions gives a rooted coloured quotient tree, and injective maps of the quotient give precisely the maps with that partition. Subtract all nondiscrete partition terms inductively on the vertex count. This recovers the injective counts. Use the first target tree itself as source. Its identity gives an injection into the second, hence a bijection by equality of the r-parts of n. This bijection preserves the root, parent and colours in both directions.

## 5. Obtain β respecting every power

Write w = V/r. On elements of order r^h the change of variables x ↦ x^{w^h} is bijective on that layer and preserves the generated cyclic subgroup and colour. For h ≥ 1 the image of x^V under the change is x^{V w^{h−1}}, the r-th power of the image of x. The root is fixed. We may thus work with the r-power tree.

For a generator x of C, each cyclic subgroup D immediately above C has order r|C|. If x is nonidentity, exactly r generators of D have r-th power x. At the identity the number is r−1 because the loop is removed. All generators of D have isomorphic coloured descendant trees, as a unit exponent modulo the exponent of B_r sends any chosen generator to any other and acts on the whole tree.

Recover the coloured cyclic-subgroup tree by induction upwards from the leaves. At a vertex first replace each child subtree by its already decoded type, then group equal types. Divide these multiplicities by r away from the root and by r−1 at the root. Each overgroup contributes exactly that many copies of its decoded type, so merging equal types before division loses no information. This rule includes r = 2. The two subgroup trees are therefore isomorphic.

Choose generators recursively along corresponding trees, with each child generator powering to its chosen parent generator. Send each unit power of a chosen generator to the same power of the corresponding generator. This is independent of the representative modulo the common cyclic order. It respects unit exponents and the r-th power by construction, hence every integer exponent by factoring out the r-part, treating zero separately. Each element belongs to exactly one generator set. Take the product of these bijections over all primes to obtain β. Each primary component of an element is a power of it by the Chinese remainder theorem, and their product is the element. Hence its fixed subgroup is exactly the intersection of their fixed subgroups. Bijections preserve intersections, giving α(F_b) = F′_{β(b)}. When n = 1 the empty product gives the unique map of trivial complements.

## 6. Replace α by an isomorphism γ

Temporarily write A additively. For b of order d average the operators 1,b,…,b^{d−1}, multiplying their sum by an inverse of d modulo m. This is an idempotent e_b with image F_b. For the trivial kernel take the unique endomorphism. All idempotents commute because B is abelian. Successive decompositions by image and kernel give a direct sum of A_T over subsets T of B, where e_b acts as identity for b in T and zero otherwise. Index the target decompositions through β. In particular the intersection I_S of the F_b for b in S equals the sum of A_T over T containing S, including I_empty = A.

For each h ≥ 0 the sizes of I_S killed by U^h agree with those on the target, since α respects U and the identity and carries every fixed group to its counterpart. These sizes multiply over the summands. Starting with S = B, divide out the already recovered factors for strict supersets. This gives matching sizes for the U^h-torsion of every A_T. All divisors are positive.

For each prime s dividing m, the s-adic valuation of this last size equals the sum of min(h,a) over the cyclic s-primary factors of order s^a. Consecutive differences count factors of exponent at least h, hence determine the complete multiplicities. The classification of finite abelian groups gives an isomorphism on each pair of corresponding summands. Their direct sum γ carries each F_b to F′_{β(b)}. The bounded row result in CyclicLayers.lean is optional here.

## 7. Assemble the map

Return to multiplicative notation. Send [b,u,c] to [β(b),γ(u),γ(c)]. The fixed-subgroup identities make the formula well-defined for all cosets. The inverse uses the inverse maps. Step 1 and compatibility of β and γ with all powers give the required identity for every integer t. This last implication is Reconstruction.reconstruct in Lean.
