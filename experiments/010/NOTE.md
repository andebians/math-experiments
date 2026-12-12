# How many powers must be matched together?

Experiment 010 · Opening note · 12 December 2026

## 1. Quantifiers

Write $G\equiv_k H$ when for every list $t_1,\ldots,t_k$ of integers there is a bijection $f:G\to H$ satisfying $f(x^{t_i})=f(x)^{t_i}$ for every $x$ and every listed exponent. Repetitions are allowed. Write $\equiv_\infty$ when one bijection works for all integers. For finite groups of order $N$ residues modulo $N$ suffice by Lagrange's theorem.

| Here | In [004](../004/note.tex) | Requirement |
|---|---|---|
| $\equiv_1$ | $\sim_5$ | Individual power digraphs agree |
| $\equiv_k$ | $\sim_5^{(k)}$ | A witness for each list of length $k$ |
| $\equiv_\infty$ | $\sim_2$ | One witness for every exponent |

The subscript 2 has different meanings in the two conventions. We ask whether $\equiv_2$ equals $\equiv_\infty$. A failed triple with all pairs successful would disprove equality. A proof that all pairs suffice for triples alone would still leave longer lists to consider.

## 2. A four-variable test

Let $r_X(w)$ count the square roots of $w$ in $X$. Define

$$D_u(X)=\sum_{w\in X}r_X(w)r_X(w^2)r_X(w^u).$$

This counts tuples $(w,a,b,c)$ with $a^2=w$, $b^2=w^2$, $c^2=w^u$. A witness for powers $2,u$ preserves the count. Coordinatewise solutions give $D_u(X\times Y)=D_u(X)D_u(Y)$. The all-identity tuple makes the count positive.

**Calculation.** For the first family $G_B,H_B$ of [004, Theorem A(b)](../004/note.tex), let $m=|B|>1$ be odd and $u$ an odd multiple of the exponent of $B$. Then

$$D_u(G_B)-D_u(H_B)=128m^4(m-1).$$

Indeed the square-root table in that proof has support on $w=(b;z)$ with $b=(b_1,b_2)\in B^2$ and $z\in\{1,z_0,z_1,z_2\}$. Write $a=4m[b_2=0]$, $d=4m[b_1=0]$ and $e=8m^2[b=0]$, where brackets denote indicators. In this order of $z$ the two rows of root counts are

$$ (8+a,a+e,d,d),\qquad(8+a,d+e,a,d). $$

Since $w^2=(2b;1)$ and $w^u=(0;z)$, the second factor is $8+a$ and the third runs through $(8+4m,4m+8m^2,4m,4m)$ in both groups. The difference is therefore $8m^2\sum_b(8+a)(a-d)$. The linear terms cancel and the sum inside the factor is $(4m)^2(m-1)$.

For $B=C_3$, abbreviate the groups to $G,H$. The [checker](check.py) computes $D_3(G)=223488$ and $D_3(H)=202752$ directly from multiplication. The individual digraphs agree by Theorem A(a) of 004. For the cyclic tests the checker also verifies this by stripping incoming trees and comparing the resulting decorated directed cycles up to rotation. The tested second exponent is $u=m$.

**Consequence.** For $0\le i\le n$ the groups $G^i\times H^{n-i}$ of order $288^n$ are all individually power-equivalent, using products of witnesses. Their scores $223488^i202752^{n-i}$ are strictly increasing. Hence they occupy $n+1$ distinct two-power classes, distinguished by the same pair $2,3$.

## 3. Any strict step amplifies

Suppose $G\equiv_k H$ and a fixed list $T$ of length $k+1$ has no simultaneous witness. Regard each group as a finite set with one labelled unary operation for each entry of $T$. Some finite test structure $F$ with those labels has different numbers of operation-preserving maps into the two groups.

If every count agreed, injective counts would also agree by induction on the test size. Partition a test by equal images under a map. Its kernel partition respects each operation, and the map corresponds uniquely to an injective map out of the quotient. Subtract the contributions of all nondiscrete compatible partitions. Taking the structure of $G$ as the test now gives an injection into the structure of $H$ by comparison with the identity. Equal sizes make this an isomorphism, a contradiction.

This is the classical homomorphism-count method associated with L. Lovász, *Operations with structures*, Acta Math. Acad. Sci. Hungar. 18 (1967), 321–328. Every test count here is positive because a constant map to the group identity works. Counts multiply on products. Thus the same $n+1$ construction works at levels $k,k+1$, and the same list $T$ still separates each distinct pair of mixtures.

Mixing copies of a single pair cannot move its first failure to a later level. Lists that work on the factors work coordinatewise, and each failing list has its own positive separating count as above. This rules out one simple strategy for constructing a gap between two and three.

## 4. Research priorities and inherited results

* [One exponent per prime](../004/prime-powers.md) and [colouring the primes](../004/mixed-primes.md) give proposed upper bounds. A three-prime counterexample must have all three prime pairs mixed under the latter argument.
* [Coprime abelian split factors](../004/hall-pair.md) and [nonabelian complements](../004/dihedral.md) give positive cases. [Separate twists](../004/rotation-reconstruction.md) extends the second test under explicit restrictions.
* The [rotation family](../004/rotation-family.md) has additional content beyond unbounded multiplicity. Powers 35 and 36 admit a common witness while 2 and 3 detect the difference. Passing one chosen pair does not establish $\equiv_2$.

The first search target is a pair of groups with three mixed primes for which **every** pair of residue classes passes and some triple fails. At common exponent 42, after individual tests this means 861 unordered pairs of distinct residues, including zero and composite exponents. Record explicit witnesses or a proved reduction covering them. For a failed triple, seek a small separating count or a verifiable nonisomorphism certificate. Independent review of the inherited reductions and a targeted literature audit remain pending.
