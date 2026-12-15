# 014 · A finite criterion using fixed-subgroup intersections

16 December 2026 · AI-assisted proof draft, pending independent review. This extracts an alternative decision procedure from the projection argument in [014, Sections 1 and 5](experiments/004/hall-pair.md). It does not assume its rooted-tree reconstruction theorem.

## Input and criterion

Let $G=A\rtimes B$ and $G'=A'\rtimes B'$ have finite abelian factors with matching kernel and complement orders and $\gcd(|A|,|B|)=1$. Write $F_b=C_A(b)$ and similarly on the target. For $S\subseteq B$ let $I_S=\bigcap_{b\in S}F_b$, with $I_\emptyset=A$. Put

$$
U=\operatorname{rad}(|A|),\qquad
d=\Omega(|A|),\qquad e=\max_{p\mid |A|}v_p(|A|).
$$

Here $\Omega$ counts prime factors with multiplicity. Set $e=0$ for the trivial kernel. Write $X[t]$ for the elements killed by multiplication by $t$ in an abelian group $X$.

**Claim.** A bijection intertwining every integer power exists if and only if there is a bijection $\beta:B\to B'$ preserving every power on the complements such that

$$
|I_S[U^h]|=|I'_{\beta(S)}[U^h]|
\qquad (|S|\le d,\ 1\le h\le e).
$$

In particular, for elementary abelian kernels of order $p^d$, just compare dimensions of intersections of at most $d$ fixed spaces, including the empty intersection. The conjugating bijection on the complement need not preserve products of distinct elements.

## Necessity

Write $[b,u,c]=((1-b)u+c,b)$ with $u\in A/F_b$ and $c\in F_b$, in additive notation. The averaging projection over the cyclic action of $b$ splits $A=F_b\oplus(1-b)A$ by coprimality. These coordinates are unique, and conjugating $(c,b)$ by $(u,0)$ gives

$$[b,u,c]^t=[tb,u\bmod F_{tb},tc].$$

A common witness restricts to a power-preserving bijection $\alpha:A\to A'$ because $A$ is the set of elements killed by the power $|A|$. It maps the set of complement-order elements (orders dividing $|B|$) onto its counterpart. These elements are exactly $[b,u,0]$. Their centralizers in $A$ are $F_b$. Commutation between kernel and complement-order elements is recognized by simultaneous occurrence as the two primary-block projections of a single element, by the Chinese remainder theorem. Thus a witness matches these centralizers as subsets via $\alpha$.

There is a subtlety here. Projecting the witness on a chosen copy of $B$ to $B'$ need not give a bijection. We instead recover a colour-preserving power bijection of the complements by counting finite systems.

Take any finite set of variables with constraints $t x_i=x_j$ in $B$ and prescribed exact colours $F_{x_i}=X_i$. In the lifted system on complement-order elements, fixing one base solution leaves coset variables $u_i\in A/X_i$ with equality modulo $X_j$ along each directed constraint. The number of lifts depends on the intersection pattern of the colours. To avoid assuming that $\alpha$ preserves coset arithmetic, restrict here to **rooted trees** with one outgoing constraint per nonroot vertex. Pin the root at identity. The lift factor for each feasible base assignment is then exactly $\prod_{i\to j}|X_j|/|X_i|$, because $X_i\subseteq X_j$ and every parent coset has that many preimages. Counts agree after division. Infeasible patterns have zero lifts and zero base solutions on both sides.

For each prime $r\mid |B|$ restrict every variable to elements of $r$-power order. The witness preserves that restriction, and every lift has the same order as its base since it is conjugate to it. Use edges with $t=r$. The resulting counts determine the coloured $r$-power tree on $B_r$:

1. Exclude nonroot images equal to zero by inclusion-exclusion. Forcing a vertex to zero forces its ancestors to zero, so contract that subtree after checking the prescribed colours.
2. The remaining maps preserve depth. Partition their vertices by equal images. Every admissible partition has constant depth and colour in each block, and the parents of each nonroot block lie in one block. Its quotient is a rooted tree. Subtract injective counts for smaller quotients to recover injective counts. Testing the first target tree itself gives a coloured isomorphism by equal sizes.
3. Decode the cyclic-subgroup tree as in the [prime-power argument](experiments/004/prime-powers.md). At the root each child subgroup has $r-1$ generators. Above a fixed nonidentity generator each child subgroup contributes $r$ generators mapping to it. Their descendant trees are equivalent by a unit power, preserving colours. Divide multiplicities of each decoded type accordingly. Match generators recursively over matched parent generators and extend by unit powers. This preserves all powers and colours.

Combine these maps across the Sylow factors of $B$. The fixed subgroup of an element is the intersection of those of its primary components, since each component is a power and the element is their product. Hence $\alpha(F_b)=F'_{\beta(b)}$. Since $\alpha$ preserves powers, this yields all required intersection counts.

## Why small subsets suffice

Starting at $A$, intersect successively with members indexed by $S$ that strictly shrink the current subgroup, stopping when none remain. Every strict reduction decreases $\Omega$ of the current order by at least one, so some $T\subseteq S$ of size at most $d$ has $I_T=I_S$. Consequently

$$
|I_S[U^h]|=\min_{T\subseteq S,\ |T|\le d}|I_T[U^h]|.
$$

The same minimum holds on the other side even if different subsets attain it. Thus the criterion supplies all intersection counts. One may also keep only one generator per cyclic subgroup because its generators have identical fixed subgroups and $\beta$ matches cyclic subgroups.

## Sufficiency

The averaging idempotents $e_b$ commute since $B$ is abelian. Split $A$ successively into image and kernel of each. Let $A_T$ be the simultaneous summand where exactly the idempotents indexed by $T$ act as identity and the others as zero. Then

$$
|I_S[U^h]|=\prod_{T\supseteq S}|A_T[U^h]|.
$$

Descending division recovers every summand's counts. For its $p$-part with cyclic orders $p^{a_i}$ the valuation at $p$ of the count is $\sum_i\min(h,a_i)$. Successive differences starting at zero recover the numbers of $a_i\ge h$, and $e$ bounds all $a_i$. Thus corresponding summands are isomorphic, including the trivial-kernel case. Their direct sum gives an additive isomorphism $\gamma$ carrying every $F_b$ onto $F'_{\beta(b)}$. The map

$$[b,u,c]\longmapsto[\beta(b),\gamma(u),\gamma(c)]$$

is well defined on cosets and preserves all powers by the coordinate formula.

## Computational implications

A finite search can enumerate power-preserving complement bijections, pruning a partial assignment as soon as a completed small subset violates a count. Check complement powers modulo the common complement order. The subset bound controls the test per candidate. It gives no polynomial bound on the number of candidates.

## A singleton test that fails

Let $A=\mathbb F_3^2$ and $B=C_2^3$. The first two basis elements flip the first and second coordinates respectively. The third acts trivially. In a comparison with the same action, swap $e_2$ and $e_1+e_3$ and fix every other element of $B$. This permutation fixes zero and hence preserves every power in the elementary abelian complement. It matches all singleton sizes, since the two swapped elements each fix a line. Yet the fixed lines of $e_1,e_2$ intersect in one point, whereas those of their images coincide and have three common points. This particular candidate fails. The identity permutation still witnesses equivalence.
