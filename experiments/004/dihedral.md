# Two maps recover every power for a class with nonabelian complements

Experiment 004 · 12 December 2026 · Conventional proof, without independent review, Lean verification or priority claim

The [finite search](mixed-search.md) led to the following result without a dimension bound. It covers examples with a triangle of [mixed pairs](mixed-primes.md), where the colouring argument gives only three maps.

## Theorem

Fix a nontrivial finite abelian group $D$ of odd order, an odd prime $q$, an elementary abelian 2-group $L$ and an elementary abelian $q$-group $C$. Let

$$B=(D\rtimes C_2)\times L\times C,$$

where the involution acts by inversion. Consider two semidirect products $A\rtimes B$ and $A'\rtimes B$ with abelian kernels of the same order $m$ coprime to $|B|$. Assume $D$ acts trivially on each kernel. The two actions may differ. Write $U=\mathrm{rad}(m)$ and use the Chinese remainder theorem to choose

* $t\equiv U\bmod m$ and $t\equiv-1\bmod |B|$,
* $v\equiv 1\bmod m$ and $v\equiv0\bmod |B|$.

A single bijection respecting powers $t,v$ implies the existence of an all-power bijection. The congruences modulo $|B|$ may equivalently be imposed modulo the exponent of $B$.

The case $D=C_3$, $q=3$ gives the complement $S_3\times C_2^a\times C_3^b$. Every one-dimensional character kills $D$ since the rotations of $S_3$ are commutators. In particular the result covers the diagonal actions of the search for all dimensions.

## 1. The data visible to the two maps

For $h\in B$ let $F_h=C_A(h)$. For arbitrary $B$, averaging the cyclic action of $h$ on $A$ gives the coordinates of [the split argument](hall-pair.md), namely

$$[h,u,c]=((1-h)u+c,h),\qquad u\in A/F_h,\quad c\in F_h.$$

This is the conjugate of $(c,h)$ by $(u,1)$, so powering by $j$ sends these entries to $h^j$, the reduced coset modulo $F_{h^j}$, and $jc$. The two projections onto $A$ and onto the elements $[h,u,0]$ are respectively the $v$-power and a sufficiently high even iterate of the $t$-power. Their images intersect only at the identity. The witness thus induces a bijection $\alpha:A\to A'$ intertwining multiplication by $U$.

The possible first components over $[h,u,0]$ form exactly $F_h$. Inversion on the second image detects $h^2=1$, including the identity. Each $h$ gives $m/|F_h|$ second components with identical fixed subgroup and identical inversion tag. Dividing the multiplicities by this number shows that $\alpha$ matches the multiset of subgroups $F_h$ with the tag $h^2=1$. It need not respect addition.

## 2. Recovering the coordinates that matter

The action factors through $E\times C$ with $E=C_2\times L$, hence all averaging projections commute. Decompose $A$ by their images and kernels, using one projection per distinct $F_h$. Commuting projections with the same image coincide, since their two products in opposite orders give the two projections. This gives direct summands indexed by membership patterns among the distinct fixed subgroups. Each fixed subgroup is the sum of the summands marked present in it.

The correspondence via $\alpha$ matches the isomorphism types of these summands. Indeed, in every intersection of fixed subgroups, counts of elements killed by $U^j$ agree for all $j$. These counts multiply over the summands present in the intersection. Descending division over the subset lattice recovers the counts for each individual summand. Their prime valuations have successive differences giving the numbers of cyclic primary factors of length at least $j$ in the usual classification of finite abelian groups. This includes the empty intersection, taken to be the full kernel.

Discard trivial summands and index the matched ones by $i$. Choose an additive isomorphism $\gamma:A\to A'$ by matching summands. For each summand the elements of $E\times C$ acting identically on it form a subgroup. Coprimality splits it as $K_i\times W_i$. Since the fixed subgroup of any action element is a sum of whole summands, membership in this subgroup decides whether the entire summand occurs. Moreover $K_i$ is either all of $E$ or a hyperplane. Every binary element acting without nonzero fixed points on the summand acts by negation there, since $x+gx$ is fixed by any involution $g$. Thus write $K_i=\ker\lambda_i$ for a binary linear form $\lambda_i$, allowing the zero form. Each $W_i$ is a subspace of $C$.

## 3. Inversion singles out the sign

Let $\sigma:E\to\mathbb F_2$ be the sign coordinate controlling inversion of $D$. For a set $J$ of indices put $K_J=\bigcap_{i\in J}K_i$ and $W_J=\bigcap_{i\in J}W_i$. The number of $h$ whose fixed subgroup contains these summands is

$$|D|\,|K_J|\,|W_J|.$$

It agrees on the two sides by Section 1 and the matching of incidence patterns. Division by $|D|$ and prime factorisation recover the two sizes separately, even if $q$ divides $|D|$.

Among these $h$, the number satisfying $h^2=1$ is

$$
\begin{cases}
|K_J| & K_J\subseteq\ker\sigma,\\
|K_J|(1+|D|)/2 & \text{otherwise}.
\end{cases}
$$

Indeed the $C$-coordinate must vanish. For sign zero the rotation must vanish too, whereas for sign one every rotation works. The two answers differ. Thus all ranks of labelled subsets of the forms $\lambda_i$ are known from the codimensions of $K_J$, and we know exactly when $\sigma$ is in their span. This gives all ranks after appending the distinguished sign form.

These ranks give a linear isomorphism of the dual spaces matching the labelled lists including the sign. Choose corresponding basis sublists of their spans. A form has coefficient one at a basis member precisely when deleting that member leaves a span missing the form, since the field is binary. Extend the matched bases to full bases and dualise in the appropriate direction. The resulting linear isomorphism $f:E\to E'$ preserves sign and takes every $K_i$ to $K_i'$.

For $C$, the intersection sizes $|W_J|$ give by inclusion-exclusion the number of vectors with each exact membership pattern. Remove zero from the all-present pattern. Each remaining pattern is a union of punctured lines, so match lines within each pattern and extend chosen generator matches by scalar multiplication. Together with zero this defines a bijection $g:C\to C'$ preserving every integer power and taking each $W_i$ to $W_i'$.

## 4. Assembly

In coordinates $(d,e,c)$ on $B$, keep $d$, apply $f$ to $e$ and $g$ to $c$. The first two coordinates give a group isomorphism because $f$ preserves sign, and the last is an independent direct factor. Thus this bijection $\beta$ respects all powers. The membership descriptions give $\gamma(F_h)=F'_{\beta(h)}$ simultaneously for every $h$. Consequently

$$[h,u,c]\longmapsto [\beta(h),\gamma(u),\gamma(c)]$$

is a well-defined bijection respecting all powers by the coordinate formula. This proves the theorem.

The argument uses the trivial action of $D$ in the simultaneous decomposition. Nontrivial rotation actions, for example the two-dimensional standard representation of $S_3$ in characteristic seven, are outside this result.
