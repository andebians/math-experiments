# 011 · Exact classification of the marker family

16 December 2026 · AI-assisted proof draft extending the [three-marker construction](experiments/004/abelian-sylow.md). No independent review, formalization or claim of priority. The classification is internal to this family.

## Statement

Fix a prime $q\ge7$, a prime power $Q$ of characteristic $p$ with $q\mid Q-1$, and $3\le m<q$. For each $m$-subset $D$ of $\mathbb F_q$ take the following $n=2q+m$ column vectors:

$$X_i=(1,0,i),\qquad Y_j=(0,1,j),\qquad Z_d=(-1,1,d),$$

where $i,j$ range over the field and $d\in D$. With a fixed $q$-th root of unity $\zeta$ of order $q$ in $\mathbb F_Q$, let $b\in B=\mathbb F_q^3$ act on coordinate $v$ of $A=\mathbb F_Q^n$ by $\zeta^{b^T v}$. Put $G_D=A\rtimes B$.

**Claim.** For fixed parameters every individual integer power map has the same functional graph up to isomorphism across this family. For two marker sets $D,E$ the following are equivalent.

1. One bijection intertwines both the $p$-th and $q$-th powers.
2. $E=aD+c$ for some $a\ne0$ and $c$ in $\mathbb F_q$.
3. The groups are isomorphic.
4. One bijection intertwines all integer powers.

Consequently the number of simultaneous classes represented by the family is exactly the number of affine orbits. For $q=7,m=3$ this is two. Thus even with elementary abelian Sylow subgroups, testing each power separately can lose information that a single pair detects.

## Individual graphs

The exponent is $pq$ since the kernel and quotient have distinct prime exponents. Form a bipartite graph between elements of order $p$ and of order $q$, joining commuting pairs. Edges correspond bijectively to elements of order $pq$ by multiplication and primary decomposition.

The two degree histograms determine each power graph. For a unit modulo $pq$, the cycles at order $d>1$ have length the multiplicative order of the exponent modulo $d$. For a multiple of both primes the map is constant. For a multiple of $p$ prime to $q$, the left vertices go to the identity, the right vertices form cycles of a common length, and the mixed elements attach as leaves at the images of their right components. Degree is constant around each cycle since nontrivial powers generate the same order-$q$ subgroup. The reverse case exchanges sides.

For $b\ne0$, the columns killed by $b^T$ are the selected points on a projective line. Write $s$ for their number. In the $q$-th power of $(u,b)$ the kernel coordinate is $q$ times the restriction of $u$ to those points, by geometric summation. Hence this line contributes

$$w_s=(q-1)Q^{n-s}$$

right vertices of degree $Q^s-1$. The factor $q-1$ counts the nonzero normals. Their neighbours are precisely the nonzero vectors supported on that line.

Through $(0,0,1)$ there are lines of sizes $q,q,m$ and $q-2$ empty lines. Each other line joins one $X_i$ and one $Y_j$, meeting the marker row at $Z_{j-i}$ if selected. Thus $qm$ lines have three selected points and $q(q-m)$ have two among these other lines.

A singleton support on a long row sees its own row, $m$ triples and $q-m$ pairs. A marker sees its row and $q$ triples. Each support contributes $Q-1$ nonzero singleton vectors, with degree the sum of the incident weights. A support of size at least two lies on at most one projective line. Each line therefore contributes $Q^s-1-s(Q-1)$ such vectors of degree $w_s$. All remaining vectors have degree zero. Both histograms depend only on the parameters.

## Detecting the affine orbit

A common witness for $p,q$ preserves the identity, the sole common fixed point. The nonidentity fibres over it recover the sides. Iterating the $p$-map $q-1$ times projects onto the $q$-component, and conversely with $q$ iterated $p-1$ times. Adjacency is joint occurrence as projections of one element. Thus the witness induces a side-preserving graph isomorphism.

The maximal nonempty left neighbourhoods under inclusion, with duplicates identified, recover the columns. Indeed each singleton is distinguished from every other by a line through just the first of the two, and all lines have positive lift weight. A larger support gives a strict subset of each of its singleton neighbourhoods. Reading which maximal neighbourhoods contain a given right vertex recovers the selected line sets.

The two lines of size $q$ recover the long rows since $m<q$ and $q>3$. The remaining columns are the markers. Select only triples meeting both long rows, which also handles $m=3$. After exchanging the target rows if necessary, there are permutations $f,g$ of the field and a bijection $h:D\to E$ with

$$g(i+d)=f(i)+h(d).$$

An exchange replaces $E$ by $-E$, an affine change. For distinct markers $d,e$ we have $g(x+d-e)-g(x)=h(d)-h(e)$ for every $x$. The nonzero step generates the additive group since $q$ is prime. Thus $g$ is affine with nonzero slope. Substitution at $i=0$ shows that $h$ is affine on $D$.

Conversely, if $E=aD+c$, the invertible linear transformation

$$T(x,y,z)=(x,y,az+cy)$$

takes $X_i,Y_j,Z_d$ to $X_{ai},Y_{aj+c},Z_{ad+c}$ respectively. Permute the kernel coordinates accordingly and send $b$ to $T^{-T}b$ on the complement. The pairing is unchanged, so this intertwines the actions and induces a group isomorphism. Every group isomorphism preserves all powers, completing the equivalence.

## Exact count

Write $C_d(k)=\binom{(q-1)/d}{k/d}$ if $d\mid k$ and zero otherwise. Burnside's lemma gives

$$
N(q,m)=\frac{\binom qm+q\sum_{d\mid q-1,\ d>1}\varphi(d)\big(C_d(m)+C_d(m-1)\big)}{q(q-1)}.
$$

Nonzero translations fix no proper nonempty subset. Each affine map of multiplier order $d>1$ has one fixed point and $(q-1)/d$ other cycles of length $d$. Choose whether to include the fixed point. There are $q\varphi(d)$ such maps because the multiplicative group is cyclic.

At $m=\lfloor q/2\rfloor$ the identity term alone gives at least $2^q/((q+1)q(q-1))$ classes. The other terms together contribute at most $2^{1+(q-1)/2}$ after division, so the identity term is asymptotically exact. Growth here is in $q$, with group order $Q^{2q+m}q^3$.

## Reproduction

Run `python3 check_markers.py` from the repository root with Python 3.9+ and the standard library. The [checker](check_markers.py) compares direct orbit enumeration against the cycle count. For $q=7,11,13$ it checks every allowed $m$ and each orbit representative, including weighted edge totals and the partition of group order. The larger cases check only the central orbit count.

| Prime | Central marker count | Orbits |
|---:|---:|---:|
| 7 | 3 | 2 |
| 11 | 5 | 6 |
| 13 | 6 | 14 |
| 17 | 8 | 95 |
| 19 | 9 | 280 |
| 23 | 11 | 2694 |

The code does not test arbitrary graph isomorphisms. The necessity of affine equivalence rests on the neighbourhood argument above. The [two-power reconstruction argument](experiments/004/hall-pair.md) concerns a wider class and is independent of this proof.
