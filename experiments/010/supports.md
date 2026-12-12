# Recovering dependent profiles by their common support

Experiment 010 · 12 December 2026 · Resolving the [entropy control](entropy.md)

**Theorem.** Put $B=\mathbb F_7^m$ for $m\ge1$ and $F=B\rtimes C_6$, where the involution negates $B$ and the element of order three doubles it. Let $n\ge1$. For a finite group $H$ of exponent 42 the following implications hold.

* Against $F^n$, the two pairs $(21,2),(28,36)$ suffice for a single all-power bijection.
* Against $F^n\times K$ for **any** finite $K$ of exponent dividing 21, the four pairs $(21,2),(28,36),(28,9),(36,35)$ suffice.

Each pair may have its own witness. There is no product assumption on $H$. For $m=1,n=2,K=1$ this settles the order-1764 example where both degree-conditioned tests fail. The new ingredient is a common label for each odd point that can be read in two different views.

## 1. Two views and a counting test

Use augmented primary axes $X,Y,Z$ of orders dividing 2, 3 and 7, including 0. The cut $(21,2)$ sees the actual sets $P(u)=N_X(u)$ on a shared $X$ for both odd axes. The odd weight pair $(28,36)$ sees the compatibility matrix of $Y,Z$ and the sizes $D(u)=|P(u)|$ via entries against 0. For a compatible pair $y,z$ its positive entry is $|P(y)\cap P(z)|$ by [the coordinate description](nine.md).

Here is a general two-pair test. In the cut, count **all** odd pairs by the triple
$$ (D(y),D(z),|P(y)\cap P(z)|). $$
In the weight view count compatible pairs by that same triple. If each second count is either zero or the full first count, the odd relation is forced on the cut. This also works after merging triples into any specified buckets. The counts transfer separately, so the comparison group must use precisely the same full buckets. This gives all three relations on the same axes.

## 2. The local computation

Write $b=|B|$ and $r=b+1$. In one $F$ the axis sizes are $r,1+2b,b$ respectively. Indeed each nonidentity complement element acts without nonzero fixed vectors, so all translates of that element are conjugate by translations. Each nonidentity point on $Y$ commutes with exactly one involution, since the centraliser of an order-three complement element is the complement itself. Each nonzero translation on $Z$ commutes with no involution. No nonzero $Y,Z$ pair commutes.

For an odd point let $S$ be the subset of the $n$ copies where its odd coordinate is nonzero, ignoring $K$. For $y,z$ write $S,T$ for their respective supports. The odd factor contributes no involutions. Multiplication of local counts gives

$$ |X|=r^n,\quad D(y)=r^n(2/r)^{|S|},\quad D(z)=r^n(1/r)^{|T|}, $$
$$ R(y,z)=\frac{|X|\,|P(y)\cap P(z)|}{D(y)D(z)}
=(r/2)^{|S\cap T|}. $$

In a shared active coordinate the intersection consists just of 0, giving the factor $r/2$. Each other coordinate gives one. In particular both support sizes are determined by the two degrees. Call a pair eligible if $R=1$. Eligibility in the cut means disjoint support. In the weight view **every positive cell** satisfies $|X|w(y,z)=D(y)D(z)$. Thus in any comparison group every edge must be eligible. For trivial $K$ the reference uses every eligible pair, proving the first assertion by Section 1. The same argument works if all odd cross-pairs in $K$ commute.

## 3. Recovering named supports when eligible pairs can be missing

Now allow arbitrary $K$. Transport the cut from the reference to $H$, labelling each odd point there by its transported support. This is a temporary choice, made independently of the weight witness. Eligibility is disjointness in these labels. We show that the weight witness can be aligned with them.

On either odd axis call a point a probe if its support size is one and its degree to the opposite odd axis is maximal among such points. Both defining numbers are visible in the weight matrix. In the reference every singleton support has probes, by taking the $K$ coordinate to be 0. A probe sees **all** eligible opposite points. Indeed each singleton support excludes exactly the points active at its one index, so the number eligible is independent of the index. The upper bound is attained by the indicated choice. The same is true in $H$ because the cut transfers this bound for every singleton and the weight view transfers the maximum degree.

Consequently two probes on opposite sides fail to commute exactly when their singleton labels agree. Each index occurs among probes in $H$ on both sides. To justify this without assuming alignment, in the reference the graph of missing edges between the two probe sets is a disjoint union of $n$ nonempty complete bipartite graphs, one per index. The weight witness transfers this graph. Under the cut labels in $H$ each index can supply at most one such nontrivial component. Thus all $n$ indices occur on both sides.

The weight witness permutes these components. Relabel the cut identification by a permutation of the identical $F$ factors so the indices match. Every point's support is now the set of indices of opposite probes it misses. Hence the two witnesses agree on support labels, even though they may still differ on points.

## 4. Recovering the remaining intersections

On either odd axis let $Q$ denote the profile towards the opposite odd axis. Support is a function of $P$ via the cut (a nonzero coordinate restricts the corresponding projection of $P$), and of $Q$ by the probe test. These statements hold in both groups. With a uniform point on the reference axis, conditional on its support, $P$ and $Q$ are independent. Indeed $P$ depends only on the $F$ coordinates, while $Q$ depends only on the support and the independent $K$ coordinate.

Write $H_0$ for Shannon entropy. The quantity
$$ H_0(P)+H_0(Q)-H_0(S)-H_0(P,Q) $$
therefore vanishes, writing $S$ for the support on either side. The four terms transfer separately. The two extra cuts count equal rows and thus give the joint type multiplicities by [entropy, Section 1](entropy.md). Since support is common to both profiles, this quantity is conditional mutual information. The elementary divergence argument in [entropy, Section 2](entropy.md) applies with support in place of degree. Hence for each pair of profile types with the same support $s$ their intersection size in both groups equals
$$ n_{p,q}=n_p n_q / n_s. $$
Types with different supports have empty intersection. This forces the remaining matching. Retain the cut's identification of $X$ and the odd weight witness's matching of $Q$ types. Within each matched intersection reserve 0 when present and match cyclic generator sets equivariantly. The three relations are preserved, so multiplication of the corresponding commuting primary components yields the all-power bijection. The same finishing step applies to Section 1.

## 5. Scope and checks

For $n\ge2$ the old degree condition fails on both axes even with arbitrary $K$. At singleton degree, two different supports give distinct $P$ types and distinct $Q$ types by the probe test, so crossing these types gives zero despite positive marginals. When $K=C_7\rtimes C_3$ with doubling, some eligible pairs are missing even in the bucket with both supports empty. The two-pair counting test alone then does not decide that bucket.

Run **python3 supports.py** with [entropy.py](entropy.py) alongside it. The checker computes the two power views and joint cut counts on small groups and tests probe alignment after independent relabellings. These are finite checks of an AI-generated proof without independent review, formal verification or a claim of novelty. The unrestricted exponent-42 question remains open.
