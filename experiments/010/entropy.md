# Four power pairs without rank assumptions

Experiment 010 · 12 December 2026 · Follow-up to [the two linear systems](mixing.md)

**Theorem.** Let $G,H$ be finite groups of exponent 42. Suppose that on $G$ the two conditional independence tests in Section 2 hold. If each of

$$ (21,2),\quad (28,9),\quad (36,35),\quad (28,36) $$

admits a common intertwining bijection between the groups, then one bijection works for all powers. The witnesses may differ. Only $G$ needs to be tested. The list replaces two of the four pairs in the previous result. This does not assert that the old four have the same force.

Consequences include **every direct product of factors involving at most two primes each**, with total exponent 42, and an infinite family of directly indecomposable groups involving all three primes. There are no rank or weight factorisation assumptions. Conditional independence remains a restriction.

## 1. What a cut counts

Use [the primary coordinates](nine.md) $X,Y,Z$ of orders dividing 2, 3 and 7, including the identity 0 in each. Write profiles for actual sets of commuting neighbours on another axis. For each orientation $(U,V)=(Y,Z),(Z,Y)$ choose a uniform point $u$ in $U$. Put

$$ P(u)=N_X(u),\qquad Q(u)=N_V(u),\qquad D(u)=|P(u)|. $$

In particular all these sets contain 0. A type is a fibre of the indicated function.

* The cut $(21,2)$ identifies the two relations $XY,XZ$ with **the same** labelling of $X$. The face permutation distinguishes the nonzero single coordinates by periods two and three and mixed points by period six. In particular it gives the sizes of the $P$ types.
* The weight pair $(28,36)$ gives the odd relation $YZ$ by positivity. The cell against the other origin counts $D(u)$ for each $u$. Thus the sizes of the $(Q,D)$ types and of the $D$ types are known.
* The cut at $U$, respectively $(28,9)$ or $(36,35)$, gives the multiset of sizes of the **joint** $(P,Q)$ types. Take the incidence matrix between the axis and the opposite face as in [nine tests, Section 4](nine.md). The row for $u$ consists of all face points $(x,v)$ with $x\sim v$, $x\in P(u)$ and $v\in Q(u)$. Identical profiles give identical rows. Conversely the columns $(x,0)$ and $(0,v)$ exist for all $x,v$, so identical rows imply identical profiles. Count equal rows including the origin. We need no way to distinguish the single odd columns from mixed columns by period.

The last observation is important. The cut can count joint types without telling us which two marginal types produced each count.

## 2. Recovering the intersections

**Test on each odd axis.** Within each fixed $D$ class require $P$ and $Q$ to be independent. In counts, let $n_p$ be the number of points of profile $p$ towards $X$, let $n_{q,d}$ count profile $q$ towards $V$ and degree $d$ towards $X$, and let $n_d$ count degree $d$. For $d=|p|$, require

$$ n_{p,q}\,n_d=n_p\,n_{q,d}, $$

where $n_{p,q}$ counts simultaneous profiles. Zero cells are included.

The condition transfers even though the four witnesses need not agree. For a partition $R$ write $H(R)=-\sum_r (n_r/|U|)\log(n_r/|U|)$ over positive types. Since $D$ is a function of $P$, the difference

$$ H(P)+H(Q,D)-H(D)-H(P,Q) $$

is the divergence between the actual joint distribution $a_{pq}=n_{p,q}/|U|$ and the proposed distribution $b_{pq}=n_p n_{q,d}/(n_d |U|)$. Indeed expanding $\sum_{a>0}a\log(a/b)$ gives the displayed expression. The proposed entries sum to one and are positive wherever $a$ is positive. By $-\log t\ge 1-t$ the sum is at least $1-\sum_{a>0} b\ge0$, with equality exactly for $a=b$, including the zero cells.

All four entropies are determined separately by Section 1. Thus vanishing transfers. Equivalently one can check the exact integer identity

$$ \prod_{p,q} n_{p,q}^{n_{p,q}}\prod_d n_d^{n_d}
=\prod_p n_p^{n_p}\prod_{q,d} n_{q,d}^{n_{q,d}}, $$

omitting zero counts. No rounding is needed.

Keep the cut's identification of $X$ and the induced matches of $P$ types. Independently keep the odd weight witness's matches of $Q$ types and degrees. The count formula now makes every intersection size agree. Inside each matched intersection reserve the identity where applicable, then match cyclic generator sets equivariantly. These sets lie inside intersections because taking a nonzero power modulo the prime preserves commutation. Incidence with $X$ depends only on $P$, and the odd relation is constant on pairs of opposite $Q$ types. Hence these changes preserve all relations. Map a product of commuting primary components to the product of their images. Uniqueness of primary coordinates proves bijectivity and the generator matching gives compatibility with all powers.

## 3. Scope beyond the linear systems

The conclusion of [mixing, Section 2](mixing.md) is unconditional independence of $P,Q$ on each odd axis. This implies our conditional test since $D$ is a function of $P$. The chain fallback also passes since then $D$ specifies $P$.

In a direct product of factors involving at most two primes each, a uniform point on an odd axis has independent local coordinates. Its $P$ and $Q$ depend on disjoint sets of factors. Thus independence holds even if the compressed matrices are rectangular or singular. More generally it suffices that each factor has unconditional independence on both odd axes, since the two product profiles are Cartesian products of the local ones.

For a concrete rank failure let $L=\mathbb F_3^3\rtimes C_2^2$, with the three nontrivial sign characters on the three coordinate lines. Consider $L\times D_{14}\times(C_7\rtimes C_3)$ as in [mixing](mixing.md). In $L$ an involution acts on the translations by its nonzero binary projection, and every nonzero projection occurs. Thus the augmented involution rows towards the translations have four types. The translation columns have five types, from the whole binary space, its three lines and zero as stabilisers. The other factors do not change this compressed $XY$ matrix. It has at most rank four for five columns even before row restriction. All three colour pairs have missing edges.

## 4. Directly indecomposable examples

For positive $m,n$ put $A=\mathbb F_3^m$, $B=\mathbb F_7^n$ and take

$$ G=(A\times B)\rtimes(\langle s\rangle\times\langle t\rangle), $$

where $s$ has order two and negates both spaces, while $t$ has order three, fixes $A$ and doubles $B$. The order is $6|A||B|$. The cube of a point projecting to $t$ or $t^2$ is trivial by $1+2+4=0$ on $B$ and characteristic three on $A$. Points projecting to $s$ square to 1, and those projecting to $st^{\pm1}$ have sixth power 1 by geometric summation. The translation subgroup has exponent 21, so the group has exponent 42.

A nontrivial direct decomposition would have an odd factor, since the 2-part is two. It would centralise $s$. But $C_G(s)=\langle s,t\rangle$, whose only nontrivial odd subgroup $\langle t\rangle$ is not normal, as seen by conjugation with a nonzero translation in $B$. This proves indecomposability.

The involutions are $(a,b,s)$, and $Z=B$. A nonzero element of $B$ commutes with no involution, so on $Z$ the degree determines $P$. On $Y$ write $u=(c,e,t^j)$, with $e=0$ required if $j=0$. Commutation with $(a,b,s)$ requires $2c=0$ and $(1-2^j)b=2e$.

* For $j=0$ the identity has full profile, and all other points have $P=\{0\}$.
* For $j\ne0$ and $c\ne0$ again $P=\{0\}$. For $c=0$ there is one possible $b$ and all $a$ are allowed, giving $D=1+|A|$.

Only the last degree has varying $P$, and there $Q=\{0\}$ is constant. Hence both tests pass. Unconditional independence on $Y$ fails since the full $P$ occurs only at the identity and $Q$ is not constant. The profiles of size $1+|A|$ are incomparable for different $b$. Also the old weight identity fails at the compatible pair $s,t$ since they each fix only 0 on $B$ and $|B|>1$.

## 5. Verification

Run **python3 entropy.py** with assertions enabled. The [checker](entropy.py) uses explicit group operations for small examples and compares joint cut multiplicities with profile counts. This is an AI-generated working proof without independent review, formalisation or a priority claim. It does not settle exponent 42 in general.

The cases $(m,n)=(1,1),(2,1),(1,2)$ have orders 126, 378 and 882. Both axes fail unconditional independence and pass the conditional test. The example of order 31752 in Section 3 passes both tests even with the four-by-five matrix.

**Negative control.** Take two copies of the construction with $m=0,n=1$, so the order is $42^2$. On $Z$ a point nonzero in just one factor has degree eight towards $X$. Which factor is nonzero determines both its $X$ profile and its $Y$ profile, since the only order-three-axis point fixing a nonzero translation in one factor is 0. The two resulting profiles on each side can only occur in matched pairs. The crossed intersections are empty despite positive marginals. The test therefore fails. The checker detects failure on both axes. This is not a counterexample to the power-map implication.
