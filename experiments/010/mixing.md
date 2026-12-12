# Reconstructing across incomparable maximal classes

Experiment 010 · 12 December 2026 · After [greatest neighbours](anchors.md)

**Result.** Four exponent pairs suffice for a class with arbitrarily many incomparable maximal neighbours in all three colours. The criterion below is one-sided. For example, if

$$G=S_3^a\times D_{14}^b\times (C_7\rtimes C_3)^c,\qquad a,b,c\ge1,$$

any finite group of exponent 42 passing these four tests against $G$ has a single all-power witness against $G$. Here the dihedral group has order 14 and the action on $C_7$ is doubling. The comparison group need not be given as a product. No greatest-neighbour or degree-block hypothesis is used.

## 1. Data and criterion

Use the [primary coordinates](nine.md) $X,Y,Z$ of orders dividing 2, 3 and 7 respectively. **Include 0**, the identity, on every axis. Write $u\sim v$ for commutation between axes. A profile of a point towards a second axis is its actual set of compatible points there. A type towards that axis collects all points with the same profile, including 0 if applicable. Use the following four pairs, with a separate bijection allowed for each.

| Pair | Data used |
|---|---|
| $(21,2)$ | Both relations $XY,XZ$ on the same $X$ |
| $(28,36)$ | Relation $YZ$ |
| $(21,28)$ | Number of common $Z$ neighbours at compatible $x,y$ |
| $(21,36)$ | Number of common $Y$ neighbours at compatible $x,z$ |

Indeed the cut distinguishes the single odd coordinates by periods 2 and 3 under squaring on the odd face, with period 6 for mixed points. Its axis and face projections are powers of the input maps. The weight pairs count simultaneous fibres, positive exactly at compatible entries. All origins are intrinsic by composition. In a weight matrix for $X,U$ with remaining axis $V$, the entries $w(x,0),w(0,u),w(0,0)$ count the respective $V$ degrees and $|V|$.

**Criterion.** Check the following conditions on the reference group for **both** $(U,V)=(Y,Z),(Z,Y)$.

1. At every compatible $x,u$ the weights satisfy
   $$w(x,u)w(0,0)=w(x,0)w(0,u).$$
2. Form the zero-one matrix $A$ with rows $X$ and one column per type of $V$ towards $X$. Its entries indicate compatibility. For every $u\in U$, restricting to rows $x\sim u$ leaves full column rank over the rationals. Keep the original columns even if restrictions coincide.
3. The matrix $B$ with rows $U$ and one column per type of $V$ towards $U$ has full column rank.

Each condition passes to the comparison group. Condition 1 is internal to one weight matrix. Condition 2 is why we use the **joint** cut. It would be unsafe to align two independent pair witnesses on $X$. Condition 3 uses only the odd relation. These checks can be made on compressed rows since duplicate rows do not affect rank.

## 2. Two linear systems force the missing matching

Fix one orientation $U,V$. Let $V_i$ be the types towards $X$ and $W_j$ the types of the same axis towards $U$. We claim that the sizes of their intersections are forced:

$$ |V_i\cap W_j|=\frac{|V_i|\,|W_j|}{|V|}. $$

For fixed $u$, write $h_i$ for the number of $v\in V_i$ compatible with $u$. For each $x\sim u$ the common-neighbour count gives

$$ \sum_i A_{xi} h_i=w(x,u)
=\frac{w(0,u)}{|V|}\sum_i A_{xi}|V_i|. $$

By condition 2 this implies $h_i=|V_i|w(0,u)/|V|$ for each $i$. We never need a row equation at an incompatible pair.

Now fix $i$ and write $m_j=|V_i\cap W_j|$. For every $u$, the result just obtained reads

$$ \sum_j B_{uj}m_j=\frac{|V_i|}{|V|}\sum_j B_{uj}|W_j|. $$

Condition 3 proves the claim. This also gives an arithmetic check, since the indicated products must be divisible by the axis size.

Apply the claim separately to both odd axes in both groups. Keep the cut's identification of $X$. The cut matches odd types towards $X$ with their sizes. Independently the odd relation identifies the two sets of odd types towards each other and their sizes. For each odd axis, match the intersections of the two partitions by the formula. There is no conflict since $YZ$ incidence depends only on the two odd-facing types and incidence with $X$ only on the $X$-facing type. Reserve 0 in its matched intersection on each axis. On each remaining block match whole cyclic generator sets equivariantly, possible since profiles are invariant under taking nonzero powers modulo the relevant prime. Involutions need no adjustment. Multiplying the images of the commuting coordinates gives a bijection intertwining every power.

## 3. A product theorem

More generally take a direct product of finite groups of exponent dividing 42, each involving at most two primes, with total exponent 42. Assume that in each factor involving two primes, its augmented compatibility matrix between those primes **after merging duplicate rows and columns** is square and nonsingular. Then the criterion holds.

Indeed each augmented axis is a Cartesian product. For a uniformly chosen $v\in V$, compatibility with $x$ and with $u$ tests disjoint sets of factors, so the counts factor as in condition 1. For any pair the compressed matrix is the tensor product of the corresponding compressed factor matrices, with irrelevant factors contributing a single one. All combinations of profiles occur and distinct combinations remain distinct by testing one factor at a time with zeros elsewhere. Hence the matrices have full rank. For condition 2 every row type towards $V$ has a representative supported only on factors involving both $X$ and $V$. This representative commutes with **every** $u$, so the restriction loses no row type.

In the displayed family the three factor matrices after compression are all
$\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$, as the two active primes in each factor never commute. All three relations have missing edges. A nonzero point has a support of active factors, and incidence across colours is disjointness. Within a colour, inclusion of full neighbourhoods is reverse inclusion of supports, since each differing factor can be probed by a point of its other prime there. Thus the maximal classes are exactly the singleton supports. An involution in one symmetric factor sees all $b+c$ singleton supports of order seven. An element of order seven in one dihedral factor sees all $a+c$ singleton supports of order three. An element of order three in a last factor sees all $a+b$ singleton supports of involutions. In each case the maxima are pairwise incomparable.

## 4. Limits and checks

The rank restriction is substantive. Take the dihedral group of order 42 times the nonabelian group of order 21. In the first factor a nontrivial rotation of order three commutes with no reflection. Thus for this $u$ only the identity row of $X$ survives, while $Z$ has two distinct types towards $X$ according to whether the first coordinate is trivial. Rank drops from two to one. This is a failure of the criterion, not a pair of power-equivalent groups.

**A fallback for this example.** If the profiles towards $X$ of all points of $Y$ and $Z$ together form a single chain by inclusion, $(21,2)$ and $(28,36)$ suffice. The cut transfers the chain and identifies $X$. The odd weight matrix gives both odd axes with their mutual relation, and each point’s $X$-degree from its entry against 0. In the cut there is only one subset of any given size among those profiles, so the degree specifies the entire missing neighbourhood. Match generator sets as above. In the order-882 example the only such subsets are $\{0\}$ and $X$. Thus a different test settles the rank failure.

Run **python3 mixing.py** with [anchors.py](anchors.py) alongside it. The [checker](mixing.py) works with factor multiplicities, evaluates the weights and ranks, solves both systems over the rationals and compares the recovered intersections with the actual ones. The argument is AI-generated, without independent review, Lean verification or priority claim. Unrestricted exponent 42 remains open.
