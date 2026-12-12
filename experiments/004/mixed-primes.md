# Bounding the number of powers by colouring the primes

Experiment 004 · 12 December 2026 · Research addendum on the [second open question](note.tex)

Call a pair of distinct primes $r,s$ **mixed** for $G$ if among pairs of nonidentity elements of $r$-power and $s$-power order there is both a commuting pair and a noncommuting pair. Form a graph $M(G)$ on the primes dividing $|G|$ using these edges.

**Theorem.** If $M(G)$ is $k$-colourable with $k\ge2$ and $G\sim_5^{(k)}H$, then $G\sim_2H$. Here the hypothesis allows a different witness bijection for each list of $k$ powers. The conclusion gives one for every power.

In particular, a gap between two and three requires an odd cycle of mixed pairs. With three primes **all three pairs must be mixed**. This applies to arbitrary finite groups. It complements the [coprime split result](hall-pair.md), which can also apply when there is a mixed triangle. It improves the [one exponent per prime](prime-powers.md) bound to at most the maximum of 2 and the chromatic number.

## 1. Uniform relations and selecting the exponents

The groups have the same order $N$. The two-power hypothesis already gives equal numbers of elements of each order. Pair the constant power $N$ with each divisor power to compare the fibres over the identity and use divisor inversion. For distinct $r,s$, the number of commuting pairs of nonidentity primary elements equals the total number of elements of order $r^a s^b$ with $a,b>0$, by primary decomposition. Comparing with zero and the product of the two primary population sizes detects both possible uniform relations. Hence the same colouring works in $H$, with the same uniform relations.

The trivial group is immediate. Partition the primes into independent blocks $I_1,\ldots,I_k$, allowing empty blocks. For each $r^a$ exactly dividing $N$, choose a unit $z_r$ modulo $r^a$ of order $r-1$ whose reduction has the same order. For 2 take 1. For odd $r$ one can raise a primitive root modulo $r^a$ to $r^{a-1}$. By the Chinese remainder theorem choose $t_i$ congruent to $r$ at primes in $I_i$ and $z_r$ at the others.

Fix one witness for this list. An iterate of the $i$-th map deletes the components in $I_i$ and leaves all others unchanged. Use an iteration count at least the largest prime valuation of $N$ and divisible by all $r-1$. Composing these deletions gives every block projection, including the constant identity. The witness thus identifies the sets of elements supported within each block and preserves commutation across distinct blocks. Indeed, such a pair commutes exactly when it occurs as two block projections of one element.

## 2. Recovering individual coloured prime trees

Fix $I=I_i$. Colour each block element by the set of all elements in the other single blocks that commute with it. Use the witness to put both colour sets in the same ambient set. The colour of a product of commuting primary components is the intersection of their colours since the components are powers of the product. In particular the identity has full colour.

Within this block each element is uniquely a tuple of primary components whose nonidentity support avoids every pair of primes with the uniform noncommuting relation. Conversely every such tuple is allowed. The map $t_i$ applies the $r$-power separately at each $r$. A different map $t_j$ acts by $z_r$ there. The fixed points of its $(r-1)$-fold iterate inside the block are exactly the tuples supported on

$$J_r=\{s\in I:s-1\mid r-1\}.$$

Indeed on any element of nontrivial $s$-power order the period is exactly $s-1$, including period 1 at 2. The largest prime of $J_r$ is $r$.

Process primes in increasing order. Suppose all smaller coloured primary trees in this block have already been identified. The tree for $s$ has root 1, vertices the $s$-elements, parent $x^s$ and no root loop. We show how to recover the tree for $r$.

For any finite rooted test tree $T$ with edges towards the root, require the root to map to 1, and prescribe at each vertex $v$ a subset $S_v$ that its colour must contain. Count maps to the displayed fixed set satisfying the parent equation for $t_i$, now **allowing** a loop at 1. These counts agree by the witness. For each $s\in J_r$ specify the set $D_s$ of vertices whose $s$-component is nonidentity. It excludes the root and is closed under descendants. At each vertex the active primes must be allowed together. With these patterns fixed the count factors into a product of single-prime counts, because the colour requirement holds separately at every component.

For $r$ we need the count with all nonroot vertices active. Prove equality of this count by induction on the size of $T$, starting with the one-vertex tree. For a proper pattern $D_r$ the count is already known. The inactive vertices form a rooted subtree. Contract it to the root, whose colour is full, and count maps with all remaining nonroot vertices active on this smaller tree. Subtract all terms for proper patterns. What remains is the desired count times a common positive coefficient computed from the smaller prime trees. In particular the pattern with every smaller prime inactive contributes 1 to the coefficient. Division proves equality.

These all-active counts use ordinary rooted tree maps without a loop. Inclusion-exclusion over absent colour entries gives exact-colour counts. Such counts determine the tree. Group maps by their partitions into equal images. Classes have constant depth and colour and their parents are in a single class. Each such partition gives a quotient tree and contributes precisely its injective map count. Subtracting nondiscrete contributions inductively gives the injective counts. Taking either target as source yields colour-preserving injections both ways, hence an isomorphism. This finishes both inductions.

## 3. Assembly

The colour is constant on generators of the same cyclic subgroup. Apply the [coloured cyclic subgroup argument](prime-powers.md) to each tree. This yields all-power bijections of primary elements preserving colours. No choice within a block can change the uniform commutation rule between its different primes.

For clarity, agreement with the original witness on cross-block incidence needs a separate check. The witness need not send an individual primary element to a primary element. For $x,y$ from different blocks, replace the witness image of $x$ by its new image. Its colour guarantees unchanged commutation with the witness image of $y$. Next replace the latter by the new image of $y$. Its colour guarantees unchanged commutation with every target element of the first block, including the new image of $x$, since the witness is onto on each block. Thus all cross-prime incidences are preserved in both directions. Taking products of the new primary images gives a bijection with inverse assembled the same way, and it intertwines all powers.

## Consequences and limits

For example, in $S_3\times D_{10}$ (dihedral group of order ten), the 3- and 5-elements commute across factors. The theorem handles this nonabelian example without a search. If no elements of order $rs$ exist, the corresponding pair is also uniform, since commuting nontrivial primary elements would yield such an element by taking powers.

The theorem supplies an upper bound. An odd cycle does not itself imply separation. The [mixed triangle search](mixed-search.md) tests a family beyond this criterion. Conventional AI-generated proof, without independent review, formal verification or a priority claim.
