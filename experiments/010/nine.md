# Nine tests for exponent 42

Experiment 010 · 12 December 2026 · Follow-up to the [opening question](NOTE.md)

**Theorem.** Let $G,H$ be finite groups of exponent dividing 42. Then $G\equiv_2 H$ if and only if each of the following nine pairs admits a common intertwining bijection. The bijection may vary from pair to pair.

| Distinguished prime | Link | Weight | Cut |
|---|---|---|---|
| 2 | 7, 15 | 28, 36 | 21, 2 |
| 3 | 7, 22 | 21, 36 | 28, 9 |
| 7 | 15, 22 | 21, 28 | 36, 35 |

This is a sufficient list, with no assertion of minimality. There are 861 unordered pairs of distinct residues. The quantified condition permits repeats, which follow by ignoring one entry of any successful pair. The theorem concerns the **exponent**, with no bound on group order.

## 1. Coordinates

Each element is uniquely a tuple of commuting components of orders dividing 2, 3 and 7. Indeed its three primary projections are powers 21, 28 and 36 respectively, by the Chinese remainder theorem. Conversely, a tuple of pairwise commuting components arises from their product. Denote a missing component by 0, meaning group identity. At prime $p$, the nonzero component set is a disjoint union of generator sets of cyclic subgroups of order $p$. Each set is a free transitive orbit under the units modulo $p$. A power either deletes the component or applies its unit. Compatibility with other components depends only on generated subgroups.

We will repeatedly adjust a bijection of component sets. Partition each side into classes of elements with identical neighbourhoods in the other side of an incidence graph, keeping 0 separate. If the graph isomorphism respects the sides and 0, it matches these classes with equal sizes. Since each nonzero class consists of whole generator sets for the same prime, we can match those sets and extend by unit powers. The modified maps still preserve incidence since entries are constant on products of classes. The argument also works with numerical entries instead of adjacency.

## 2. A prime retained by both powers

Suppose neither requested exponent is divisible by $k$, where $\{i,j,k\}=\{2,3,7\}$. Use the link pair of the table. Its maps are the projections onto $ik$ and $jk$. Their composition projects onto $k$. Thus its witness matches fibres over $k$-components, initially with no requirement that 0 be fixed.

In each fibre the two images are the $i$- and $j$-components compatible with that base, retaining the same base. Their intersection singles out the base. The fibre is exactly the incidence relation between the two images, including missing components. The witness identifies these rooted bipartite graphs because each point is specified by its two projections. The fibre at 0 contains the whole $ij$ relation and every other fibre embeds in it by forgetting the base. Consequently any largest fibre has the same rooted type as that at 0. We may match 0 to 0.

The nonzero bases of each rooted type are unions of generator sets. Match those sets equivariantly. For each matched pair of generator sets choose one rooted incidence isomorphism, adjusted to respect units on both sides as in Section 1. Reuse it at every base in that orbit, since the actual allowed component sets and incidences are constant there. Do the same separately at 0. The resulting bijection respects any powers retaining $k$, including those deleting both other coordinates. This use of the same isomorphism throughout an orbit is essential when a requested power changes the base.

## 3. A prime deleted by both powers

Suppose both exponents are divisible by $k$. The weight pair projects to $i$ and $j$ separately. Its witness matches the axes and their common origin. For every axis pair $(x,y)$ it preserves the number $w(x,y)$ of points with these two projections. This number is zero for an incompatible pair. Otherwise it counts the possible $k$-components, including 0.

Apply the adjustment of Section 1 to this matrix of weights. In every positive cell match the point with missing $k$-component to its counterpart, then match the remaining points arbitrarily within the cell. Both requested powers land on the face with missing $k$, where the bijection acts coordinatewise and respects units and deletions. Thus both are intertwined. In particular this argument does not assume the original witness preserved that face.

## 4. Complementary supports

If neither preceding case applies, each prime is retained by exactly one exponent. First suppose the split is $k$ against $ij$. The first cut map projects to $k$. The second deletes $k$ and acts by a unit on the opposite face, with residues 1, 2, 2 on the surviving members of 2, 3, 7 respectively. A positive iterate of this second map projects to $ij$. Hence the witness gives an isomorphism of the incidence graph between the $k$ axis and the $ij$ face. The origin is fixed by the composition of the two projections. The witness also intertwines the indicated face permutation.

Adjust the $k$ axis as in Section 1. On the face group the points by identical neighbourhoods on the axis, keeping the origin separate. These classes are invariant under all componentwise units. In each class the cycle lengths of the given permutation agree across the witness.

* If the face is $3,7$, the chosen residues have orders 2 and 3. The periods 1, 2, 3, 6 distinguish all four possible supports. Every other unit has period on a point determined by this support.
* If one face prime is 2, its unit action is trivial. Periods for the given permutation detect precisely whether the odd component is present. This suffices to determine the period for every other unit.

For the requested exponent retaining the face we therefore have identical cycle counts within corresponding classes. Match cycles in order. The two adjusted bijections preserve incidence, so they induce a bijection of the whole tuple set. It respects both requested maps since each maps directly onto its side with the prescribed unit action.

Finally the split may be empty against all primes, meaning the constant power and a unit. The construction in Section 2 already supplies a witness for the unit fixing the origin. This exhausts the cases and proves the theorem.

## 5. A finite group check

For **order** 42 there is an even shorter answer. The Sylow 7-subgroup is normal since its number divides six and is 1 modulo seven. The quotient has order six. A complement exists by Schur–Zassenhaus, or directly as follows. Choose a Sylow 3-subgroup. Its normaliser has even order since the number of such subgroups divides 14 and is 1 modulo three, hence is 1 or 7. Adjoining a normalising involution gives a subgroup of order six.

The complement is cyclic or $S_3$. On $C_7$ the order-three generator acts by 1 or, up to inversion, 2 modulo 7. The involution acts by 1 or 6. In the $S_3$ case the first action is trivial since the automorphism group of $C_7$ is abelian. This gives six presentations. The [checker](nine.py) verifies the group laws and obtains the following element-order counts.

| Action of involution on $C_3$ | Actions on $C_7$ | 1 | 2 | 3 | 6 | 7 | 14 | 21 | 42 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| trivial | 1,1 | 1 | 1 | 2 | 2 | 6 | 6 | 12 | 12 |
| trivial | 1,6 | 1 | 7 | 2 | 14 | 6 | 0 | 12 | 0 |
| trivial | 2,1 | 1 | 1 | 14 | 14 | 6 | 6 | 0 | 0 |
| trivial | 2,6 | 1 | 7 | 14 | 14 | 6 | 0 | 0 | 0 |
| inversion | 1,1 | 1 | 3 | 2 | 0 | 6 | 18 | 12 | 0 |
| inversion | 1,6 | 1 | 21 | 2 | 0 | 6 | 0 | 0 | 0 |

The fixed points of exponent $d+1$ count elements whose order divides $d$. Thus individual maps already distinguish all six groups. This small check is independent of the proof for arbitrary orders.

## 6. Why coordinate deletion alone cannot prove the general conjecture

Here is an explicit control **outside groups**. Take four vertices in each of three parts labelled 2, 3 and 7. Match 2 to 3 and 3 to 7 by equal index. Match 2 to 7 by a permutation $\sigma$ of the four indices. Compare a four-cycle with two disjoint transpositions. Both graphs are triangle-free because $\sigma$ has no fixed point.

The states are the empty face, single vertices and edges. Give each present vertex of colour $p$ a coefficient in $\mathbb F_p^\times$. Power $t$ multiplies coefficients by $t$ and deletes zeros. There are $1+4(1+2+6+2+12+6)=117$ states. The operations compose by multiplying exponents.

For any two powers, mark a colour pair when one power projects its edge to the first endpoint and the other projects to the second. Such pairs must cross between the two opposite retention patterns. They form a forest on three colours. Along this forest choose vertex bijections respecting its matchings by transporting an arbitrary root bijection. For each remaining colour pair at most one endpoint is required as a projection. Match the edges by that endpoint, or arbitrarily when neither is required. Transport coefficients unchanged. This intertwines both powers. The checker constructs and verifies these bijections for all 861 pairs.

In contrast, powers 21, 28 and 36 project onto the three parts separately. A common witness would identify the incidence graphs on singleton states, since two singletons are adjacent precisely when realised as projections of one state. Each original vertex has been replaced by its nonempty set of coefficients, with all edges between adjacent sets. Such replacement preserves the number of connected components here. One underlying graph is a 12-cycle and the other consists of two 6-cycles. No witness exists.

The 117 states cannot be a finite group power system. For instance the order would be odd yet there are nonidentity points killed by squaring. Thus this separates two from three for these abstract actions only. A positive proof for groups must use constraints beyond the tuple description and the unit actions used above.

## Reproduction

Run **python3 nine.py** with Python 3.10+ and assertions enabled. It checks binning of all 861 residue pairs, the order-42 computation, the multiplication law for the abstract power operations and every two-map witness on the control. The reduction theorem is a conventional proof. No claim of formal verification, independent review or priority.
