# One exponent per prime suffices

Addendum to the [second open question of Experiment 004](note.tex), 12 December 2026.

**Theorem.** Let $G,H$ have the same finite order $N$. Suppose one bijection $f:G\to H$ intertwines the maps $x\mapsto x^p$ for all primes $p\mid N$. Then there exists a possibly different bijection intertwining every integer power.

In particular, on groups of order divisible by exactly two distinct primes, $\sim_5^{(2)}$ equals $\sim_2$. In the notation of the note, for a fixed order $N>1$ the hierarchy stabilises by $\omega(N)$, the number of distinct prime divisors. The [elementary abelian Sylow examples](abelian-sylow.md) show sharpness for two primes. This gives no absolute bound independent of $N$.

## Proof

The trivial case $N=1$ is immediate. Composition gives intertwining for every positive exponent supported on primes dividing $N$, in particular for $N$, so $f(1)=1$. Testing divisors of $N$ shows that $f$ preserves orders. It also preserves each primary projection. Indeed, writing $N=p^a m$ with $p\nmid m$, choose a positive power of $m$ congruent to 1 modulo $p^a$. Raising to that exponent keeps just the $p$-component. Nonidentity elements whose orders are powers of different primes commute exactly when they occur as the corresponding components of some element (use their product). Thus $f$ preserves this incidence in both directions.

For each $p$, colour a nonidentity $p$-element by the set of all nonidentity elements of prime-power order prime to $p$ commuting with it. Use $f^{-1}$ to express the colours in $H$ as subsets of $G$. Give the identity a separate root colour. Generators of the same cyclic subgroup have identical colours. On the $p$-elements, $f$ identifies the coloured rooted trees whose parent map is $x\mapsto x^p$ with the root loop omitted.

**Passing from elements to subgroups.** Consider also the rooted tree of cyclic $p$-subgroups, with parent the unique index-$p$ subgroup and colours inherited from generators. The coloured element tree determines this coloured subgroup tree. At a generator $x$ of $C$, every child subgroup $D$ of $C$ supplies exactly $p$ child generators mapping to $x$ if $C$ is nontrivial, or $p-1$ if $C$ is trivial. All children arise this way.

More explicitly, work upwards from leaves. Decode each child element subtree into the isomorphism type of the corresponding coloured subgroup subtree. Count these decoded types with multiplicity, divide each count by the above factor, and attach the resulting multiset to the current colour. Induction on the remaining height proves this produces exactly the subgroup subtree at $C$, independently of the chosen generator. This also treats several distinct child subgroups of identical type. Consequently the two coloured subgroup trees are isomorphic.

**Lifting back.** Fix such a tree isomorphism. Recursively choose a generator for each nontrivial node on each side so its $p$-th power is the chosen generator at the parent (use 1 at the root). This is possible by the same fibre count. At corresponding nodes with chosen generators $u,v$, send each generator $u^i$ to $v^i$ for $i$ prime to $p$. The generator sets partition the nonidentity elements. The resulting bijection $g_p$ preserves colours and intertwines all powers. Unit exponents act within a node and each factor $p$ moves up one level, with the root fixed. The zero power is automatic.

**Compatibility.** For nontrivial $p$- and $r$-elements $x,y$ with $p\ne r$, equality of colours first replaces $f(x)$ by $g_p(x)$ without changing adjacency to $f(y)$. Equality of colours at the other endpoint then replaces $f(y)$ by $g_r(y)$ without changing adjacency to $g_p(x)$. Thus commutation is preserved in both directions even though the adjustments are independent.

Finally send each element to the product of the images under $g_p$ of its primary components. The factors commute, so these are exactly the primary components of the image. The inverse uses the inverse bijections, and powering acts componentwise. This proves the assertion.

## Verification status

Conventional proof, without Lean verification or a priority claim. The final assembly is the primary-component criterion in the original note. The additional step is to reconstruct coloured cyclic-subgroup trees before choosing compatible generators. Requiring the original witness itself to respect all powers would be stronger and generally false. On a cyclic group of prime order at least five, any permutation fixing the identity intertwines the prime power map, but one that fixes a generator and swaps two other nonidentity elements cannot respect all powers.
