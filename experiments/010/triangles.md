# Repeated triangles at exponent 42

Experiment 010 · 12 December 2026 · Research proof following [path recovery](path-recovery.md)

**Theorem.** Let $G,H$ be finite groups of exponent 42. In the reduced graph of each group assume that every class has at most two neighbouring classes of each other colour. If each of the pairs

$$ (28,36),\ (21,36),\ (21,28),\ (21,2),\ (28,9),\ (36,35) $$

admits a common intertwining bijection, then one bijection intertwines every integer power. The six input witnesses may be different. In particular $\equiv_2$ coincides with $\equiv_\infty$ within this class. No assumption about the number or the signatures of triangle components is needed.

The proof below treats the triangle case. It uses the [family structure](branches.md) and the [path theorem](path-recovery.md) for the rest. The exponent restriction does not bound the group order.

## 1. Setup and two group facts

The vertices are the elements of orders 2, 3 and 7, coloured by order. Join commuting elements of different colours. A class consists of same-colour vertices with exactly equal neighbourhoods. Ignore isolates for now. By Sections 1–2 of the branching note, classes of each colour are grouped under maximal neighbourhoods called anchors. In a triangle component there is exactly one family per colour. The three anchor classes $X,Y,Z$ of orders 2, 3 and 7 commute pairwise across colours. Each class touches at least one anchor of another colour. Every conjugation preserving the component preserves its three anchors, by colour and maximality. By the two-neighbour bound, each nonanchor class is the unique extra class of its colour touching a particular other anchor. It too is fixed setwise.

We use two facts, spelling out the classification dependency.

1. **Groups of exponent dividing 42 are solvable.** Every simple section has exponent dividing 42. Burnside's two-prime theorem leaves only nonabelian simple groups with prime set exactly $\{2,3,7\}$. The list of simple groups with three prime divisors in Ashrafi and Zhao, *On 5- and 6-decomposable finite groups*, Mathematica Slovaca 53 (2003), 373–383, [Theorem 2](https://dml.cz/bitstream/handle/10338.dmlcz/131538/MathSlov_53-2003-4_6.pdf#page=4), leaves $\mathrm{PSL}_2(7),\mathrm{PSL}_2(8),\mathrm{PSU}_3(3)$ for this prime set. The first two contain elements of orders 4 and 9 respectively: the norm-one subgroup of the quadratic field extension acts by multiplication with determinant one and has cyclic order $q+1$ before dividing out the scalar centre. In the third, with the standard Hermitian form over $\mathbb F_9$, take the diagonal matrix with entries $i,i^{-1},1$ where $i$ has order four. Each entry has norm one and the square is nonscalar. Thus all three are excluded.
2. **For a Sylow 2-subgroup $S$, the subgroup $OS$ is normal**, where $O$ is the largest normal odd-order subgroup. Here is a proof in this setting. Pass to $G/O$, which has no nontrivial normal subgroup of odd order. Write $P$ for its largest normal 2-subgroup. This is elementary abelian since the exponent divides 42. If its centraliser were larger than $P$, choose a minimal nontrivial normal subgroup of the quotient by $P$ inside that centraliser modulo $P$. By solvability it is elementary abelian of some prime order type. Its inverse image $D$ cannot be a 2-group by maximality of $P$. For an odd prime $r$, the group $D$ is the product of the central subgroup $P$ and a Sylow $r$-subgroup. That Sylow subgroup is unique and normal in $G/O$, a contradiction. Hence $C_{G/O}(P)=P$. Any Sylow 2-subgroup contains $P$ and is abelian, so equals $P$. Pulling back proves the claim.

## 2. A large subspace for each triangle

Fix a Sylow 2-subgroup $S$, viewed as a vector space of dimension $d$ over $\mathbb F_2$. Conjugate the triangle under consideration so that an anchor involution $x\in X$ lies in $S$. Every element of $S$ fixes $x$ under conjugation, hence preserves the component and each of its classes. Take $y\in Y,z\in Z$, and set $J=\langle Y\rangle$, $K=\langle Z\rangle$. These two subgroups commute, are normalised by $S$, and each centralises the two other anchors pointwise.

**Claim.** There is a subspace of $S$ all of whose nonzero vectors belong to the component, of dimension at least

$$ \min\{d-1,\ \lfloor d/2\rfloor+1\}. $$

**Odd intersection.** Suppose first that $J\cap O$ or $K\cap O$ is nontrivial. Call that intersection $N$. It is solvable, of odd order and normalised by $S$. Its last nontrivial derived subgroup is abelian and characteristic in $N$. Choose a nonzero primary part of that subgroup. It is an elementary abelian vector space in odd characteristic by the exponent restriction. The commuting involutions of $S$ are simultaneously diagonalizable there, since their minimal polynomials divide the split polynomial $t^2-1$ with distinct roots. A common eigenvector $v$ is fixed by the kernel of a sign character of $S$, of dimension at least $d-1$. The element $v$ is in the component since it centralises $x$. All nonidentity elements of the kernel are adjacent to $v$.

**Trivial odd intersections.** Suppose both intersections are trivial. For $s\in S$, the element $s^{-1}y^{-1}sy$ lies in $J$ by normalisation and in $OS$ by Fact 2. The subgroup $J\cap OS$ embeds into $OS/O$, a 2-group, and is normalised by $S$. Its product with $S$ is a 2-group, hence $J\cap OS\le S$. Therefore $y$ normalises $S$ and $[S,y]\le J\cap S\le C_S(z)$. Interchanging $y,z$ gives the analogous assertion.

On $S$ the action of $y$ has odd order. Averaging its powers gives the direct sum of its fixed space and the image of $y-1$. The latter is $[S,y]$ in additive notation. Consequently

$$ S=C_S(y)+C_S(z),\qquad x\in C_S(y)\cap C_S(z). $$

The two dimensions sum to at least $d+1$. The larger space has dimension strictly greater than $d/2$, and every nonzero vector in it belongs to the component. This proves the claim.

For $d\ge3$ the lower bound is strictly greater than $d/2$. Any two such subspaces of the same $S$ have a nonzero intersection. Thus **all triangle components are conjugate**: conjugate a chosen anchor of each into $S$ separately and the resulting components share a vertex. For $d=1$ the same conclusion follows from the unique nonidentity element of $S$.

## 3. Rank two when there is more than one orbit

Assume $d=2$ and there are at least two conjugacy orbits of triangle components. Fix one component with $x\in X\cap S$ and conjugate another from a different orbit so its anchor contains $x'\in S$. These components are disjoint. The third involution $xx'$ of $S$ cannot lie in the first component. Otherwise it would commute with some odd anchor element there, which also commutes with $x$. That element would commute with $x'$ as well, joining the two components.

Let $D$ be generated by the elements of the first component. Since $S$ normalises $D$, the subgroup $D\cap S$ is Sylow in $D$ by the order formula for $DS$. Every involution of the component can be conjugated into $D\cap S$ by an element of $D$. Such conjugation preserves its class by Section 1. Since $x$ is the only involution of the component in $S$, there is **only one involution class in the reduced component**. This says nothing about its multiplicity.

All odd-order elements of $C_G(x)$ commute with each other. To see this, write $M=C_G(x)$, whose order has 2-part four. The quotient $M/\langle x\rangle$ has order twice an odd number. The sign of its regular permutation representation gives an index-two kernel: an involution acts as an odd number of transpositions. The preimage of the kernel has order twice an odd number and is normal in M as the preimage of a normal subgroup. Apply the regular sign once more on this preimage to obtain an odd-order subgroup $W$ invariant under $x'$ and containing every odd-order element of $M$. Indeed odd-order elements lie in both kernels. Conjugation by $x'$ on $W$ fixes only the identity, since a nontrivial fixed point would have a prime-order power joining $x$ and $x'$. An involutory automorphism $\alpha$ with trivial fixed subgroup acts by inversion: $w\mapsto w^{-1}\alpha(w)$ is injective and hence onto, and $\alpha$ inverts every element in its image. Thus $W$ is abelian.

Every odd vertex touching the involution class commutes with $x$. By the preceding paragraph it commutes with the opposite odd anchor as well. **No odd vertex is attached only to the involution class.** Both conclusions hold for every triangle component, since one can always select a component of a different orbit.

## 4. Reconstructing without knowing the orbits

For each pair of colours the corresponding projection test gives the weighted bipartite view of [path recovery, Section 3](path-recovery.md). An edge carries weight one plus the number of common neighbours of the third colour. Mark the contacts containing a weight greater than one. Exactly the triangle contacts are marked.

If either group has no triangle or only one orbit of triangles, every marked contact of any fixed colour pair has the same labelled type in that group. The views agree, so this also holds in the other group, independently of its orbit count. Within each triangle match the three contact types by the degree labels of their common vertices as in [path recovery, Section 6](path-recovery.md). This recovers identical copies with their multiplicity.

Otherwise both groups are in Section 3. In the 3-versus-7 view each marked contact contains **all** odd vertices of its component. The maximum edge weight minus one gives the size of the single involution class, since the odd anchors see the whole class. The axis entries tell which odd vertices have a positive number of involution neighbours. Attach each such vertex to the entire involution class, and the other odd vertices to none of it. This recovers each triangle separately from one contact, so repeated signatures do not matter.

Subtract the reconstructed components in all six views and apply the path argument. Matching generator sets within the resulting classes and multiplying the images of commuting primary components gives the asserted all-power bijection.

**Status.** Conventional AI-generated proof with external classification input, without independent review, Lean verification or a priority claim. The argument is conditional on the preceding structural and path proofs in the sense that it uses them as lemmas. A counterexample at exponent 42 must now have at least three neighbouring classes of one colour at some class in at least one group, if these proofs hold.

## 5. Finite checks

Run **python3 triangles.py** alongside branches.py and nine.py. The [script](triangles.py) computes every cell of the (28,36) view by powering and checks the weights against commutation. The abelian controls are elementary abelian 2-groups of ranks one and three times a cyclic group of order 21.

* In the dihedral group of order 42 times a central group of order two, the central involution sees the full odd contact. Each of the 42 other involutions inverts the odd subgroup. The script recovers the single attached involution and all its neighbours from the odd view.
* In the product of the affine groups of the lines over the fields of four and eight elements times a central group of order two, the translation groups and central factor form a normal Sylow 2-subgroup of order 64. The two fixed spaces have orders 16 and 8, with intersection of order 2. Neither space alone exhausts the Sylow subgroup. There is no nontrivial normal odd subgroup since it would centralise the normal Sylow subgroup by the commutator inclusion, and the two multiplicative groups act faithfully on the translations.

These are local checks. None exhibits two nonconjugate triangle components. The proof does not require such a group to exist.
