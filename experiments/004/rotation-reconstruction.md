# Recovering powers with nontrivial rotations and separate twists

Experiment 004 · 12 December 2026 · Companion to the [rotation obstruction](rotation-family.md)

## Scope

Let $B=S_3\times L\times C$ with $L=\mathbb F_2^a$ and $C=\mathbb F_3^b$. Use $h=(r,s,l,c)$ as in the companion, with rotation coordinate $r$, sign $s$, and central coordinates $l,c$. Put $E=\mathbb F_2\times L$ and $Y=\mathbb F_3\times C$ (the rotation and central odd subgroup). Compare actions of the same $B$ on equal-dimensional spaces $A$ over $\mathbb F_7$ built from the following blocks, allowing repetitions. Write $\omega=2$ and use $R,J$ from the companion.

* Lines with action $(-1)^{\eta(s,l)}\omega^{\mu(c)}$, for linear forms $\eta$ on $E$ and $\mu$ on $C$.
* Planes with action $(-1)^{\lambda(l)}\omega^{\mu(c)}R^rJ^s$, for linear forms $\lambda$ on $L$ and $\mu$ on $C$.

**Theorem.** Suppose in every plane at least one of $\lambda,\mu$ is zero. A common witness for powers 35 and 36 on the two semidirect products implies an all-power bijection. In particular the two-exponent question has a positive answer within this class. Lines have no twist restriction. The [companion](rotation-family.md) shows why the assertion about this specific pair cannot simply drop the hypothesis. The proof concerns the displayed actions and makes no classification assumption about other representations.

## 1. Measuring the fixed spaces

Use the coordinates $[h,u,z]$ of the companion. The 36th power projects onto $A$, and the second iterate of the 35th power projects onto the complement-side elements $[h,u,0]$. The 35th power on the latter acts by inversion. As in [the trivial-rotation case](dihedral.md), we recover the subsets $F_h=C_A(h)$ with their multiplicities and the tag $h^2=1$ by dividing each lifted multiplicity by $|A|/|F_h|$. In particular we have a bijection of the two **row sets** $B$ preserving tags and all intersection sizes. No homomorphism on the rows is presumed.

For $S\subseteq B$ put $d(S)=\log_7|\bigcap_{h\in S} F_h|$. Define integer coefficients $w(K)$ by descending subtraction from

$$d(S)=\sum_{K\supseteq S}w(K).$$

This is an identifiability argument, not a proposed exhaustive algorithm. The coefficients add under direct sums. A line contributes $+1$ at its kernel. For a plane let $P$ denote its pointwise kernel and consider all distinct one-dimensional fixed spaces of its elements. For each such axis write $T$ for its pointwise stabiliser. With $j$ distinct axes the plane contributes $+1$ at each $T$ and $2-j$ at $P$. Indeed an intersection is the whole plane for $S\subseteq P$, a line if exactly one such $T$ contains $S$, and zero otherwise.

Write $K_\lambda=\ker\lambda$ and $W_\mu=\ker\mu$. In row coordinates,

$$P=\{(0,0,l,c):l\in K_\lambda,\ c\in W_\mu\}.$$

The axis data are as follows.

* For a reflection axis the stabiliser $X$ consists of $P$ and one reflection coset of $P$. The slope is $(-1)^{\lambda(l)}\omega^{-r}$ with $c\in W_\mu$. There are three axes if $\lambda=0$ and six otherwise.
* For $\mu\ne0$ there are also the two coordinate axes. Their stabilisers $Z_\pm$ have $s=0$, arbitrary $l$ (here $\lambda=0$), and $r=\pm\mu(c)$. There are no coordinate axes fixed by a nonidentity plane action when $\mu=0$.

These statements follow directly from the matrices. There is no cancellation at a negative pattern. A line kernel contains all pure rotations, $X$ contains a reflection, and $Z_\pm$ contains a row with nonzero $r$. None can equal any $P$. Thus negative patterns give the plane kernels. The tag count in $P$ is $|K_\lambda|$ and $|P|/|K_\lambda|=|W_\mu|$, determining $j$ and the number $-w(P)/(j-2)$ of planes with this pattern.

If neither action has planes, apply the [earlier theorem](dihedral.md) with $D=C_3$. Otherwise both have planes.

## 2. Identifying two-parts and three-parts without knowing the row labels

Each nonzero-weight pattern is a subgroup. For a pattern $T$, write $I(T)$ for its tagged rows including the identity. Its odd part $T\cap Y$ has size the 3-part of $|T|$, as $Y$ is the normal Sylow 3-subgroup. Although the row bijection need not identify $Y$ directly, it preserves **all intersection sizes** of odd parts by taking 3-parts of the corresponding intersection sizes. Thus containment and equality of odd parts are available as well.

A positive pattern is of reflection type $X$ precisely when its odd part is contained in the odd part of some negative pattern. This holds with its own $P$. Line kernels contain pure rotations, and $Z_\pm$ has odd elements with nonzero rotation coordinate.

We can now locate the entire set of central binary rows $L$ inside the tagged rows. If some $P$ has $|I(P)|=|L|$, it gives that set. Otherwise all plane twists $\lambda$ are nonzero. Fix a $P$ and let $K=I(P)$. Take the union of $I(X)$ over all reflection patterns with $K\subseteq I(X)$. Each such pattern has central binary slice exactly $K$ because both have size $|L|/2$ on that slice. The six axes of the chosen plane cover every reflection involution. Thus the union is $K$ together with all reflection involutions. Adjoin to $K$ the tagged rows outside this union to obtain $L$.

## 3. Reconstructing the labels of the blocks

The plane labels on the binary side are now the subsets $I(P)$ of $L$. On the ternary side a plane with nonzero $\mu$ has odd part $P\cap Y=\{0\}\times W_\mu$. We explain how to recover the line labels and all needed intersections even though coordinate-axis patterns could have the same sizes as line patterns.

For each distinct $W=W_\mu$ from a plane with nonzero $\mu$, collect the remaining positive patterns (excluding $X$) whose odd part is a hyperplane of $Y$ containing $\{0\}\times W$. These collections are disjoint because two different such $W$ span $C$, and no remaining positive pattern has odd part exactly $\{0\}\times C$. In detail, a line has odd part $\mathbb F_3\times\ker\mu'$ and belongs to the collection exactly when $\ker\mu'=W$. A coordinate-axis pattern has odd part the graph of a nonzero form, and belongs exactly for its own $W$.

Within a collection, group the weights by the exact tagged subset $I(T)$. The two coordinate-axis contributions per plane are both tagged on precisely $L$. Subtract twice the corresponding number of planes from that entry. All residual weights give line multiplicities with the specified tagged subset and ternary kernel $W$. Outside the collections all remaining positives are line patterns. Their odd parts are $\mathbb F_3\times W'$ including possibly the full $Y$.

For any list of recovered ternary kernels, intersection sizes inside $C$ are consequently known. Represent a kernel from a collection by $\{0\}\times W$ from its negative pattern, and all others by $\mathbb F_3\times W'$ from their line patterns (use $Y$ for a trivial plane twist). Take the joint odd intersection size, dividing by three exactly when no representative constrained $r$ to zero.

For lines, $I(T)$ consists of all involution rows projecting to $\ker\eta$ in $E$, including the identity. The same holds for $L$ and for $I(P)$, regarded as the preimages of the subspaces $s=0$ and $s=0,\lambda(l)=0$. For an intersection of these tagged sets, its cardinality in $E$ is the size of its part in $L$ plus one third the size outside $L$, since sign-one vectors have three involution lifts. For a nonzero plane twist $\lambda$ the subspace $s=0,\lambda(l)=0$ encodes a **pair** of binary forms extending $\lambda$ to $E$. To align it with arbitrary line forms we need more than counting intersections with this codimension-two subspace. The following argument supplies the alignment.

First use the ranks from line kernels together with the sign form alone. In binary vector spaces these give a linear isomorphism matching all the forms including sign on their spans, by choosing corresponding bases and testing membership after deletion of a basis member. Their restrictions to $L$ therefore already match, since restriction on the dual is the quotient by the sign line. Inside $L$ all labelled kernels of the restricted line forms and all $K_\lambda$ are known, with every intersection size. The binary basis argument gives an isomorphism of the full duals of $L$ matching these lists, agreeing on the span of the restricted line forms with the map already prescribed. Lift a basis extending that span to the dual of $E$ and choose corresponding lifts on the other side. Together with the map on the span of the line forms and sign this defines the required isomorphism. Dualising in the appropriate direction gives a sign-preserving linear bijection $f:E\to E'$ matching line forms and plane twists on $L$.

## 4. Ternary alignment

The ternary intersection sizes give the ranks of every labelled sublist of ternary forms. Over $\mathbb F_3$ this gives a linear bijection $g:C\to C'$ matching the kernels simultaneously. Here is a proof to avoid assuming uniqueness of representations over larger fields.

Choose corresponding basis sublists in the two spans and write the matrices of the remaining forms in these bases. Their entry supports agree by basis replacement. Ratios of corresponding nonzero entries are signs. On the bipartite support graph of rows and columns the product of these signs around each cycle is 1. Indeed on a chordless cycle the square submatrix has precisely two nonzero determinant terms. Their relative sign is determined by whether the determinant vanishes, which is known by replacing the corresponding basis columns. Chords split longer cycles and their common edges count twice. Consequently the signs factor as row signs times column signs by propagation on a spanning forest. Rescale the chosen basis and the individual forms accordingly, extend the bases to the full dual spaces, and dualise. Zero forms require no choice.

## 5. Constructing a witness for all powers

Write $f(s,l)=(s,f_0(l)+s l_0)$. The map $(r,s,l,c)\mapsto(r,f(s,l),g(c))$ in the evident coordinates is a complement isomorphism, since $f$ preserves the sign. Pull the target action back along it. Match blocks by the recovered labels. On planes the additional sign $(-1)^{s\lambda'(l_0)}$ can be removed by changing basis with $\operatorname{diag}(1,-1)$ when needed, since this commutes with $R$ and negates $J$ under conjugation.

All lines now have identical fixed-space rules. The same is true on planes with $\mu=0$. On each remaining plane $\lambda=0$ and the ternary forms agree up to sign. For a sign discrepancy apply the [control construction](rotation-family.md) on that plane alone. On the kernel vector interchange the axes only for vectors lying on the axes. On the coset coordinate swap the two coordinates linearly for $s=0,r\ne0$ and use identity otherwise. When taking a power sends a rotation to a nonrotation, its exponent is divisible by three, so $c$ vanishes as well and the target coset on this plane is trivial because $\lambda=0$. All other transitions keep the chosen coset rule. The kernel transformation commutes with scalar multiplication.

Taking these maps blockwise is well-defined because fixed spaces and their quotients decompose by blocks. It yields a bijection respecting every integer power. This proves the theorem.

**Status.** Conventional AI-generated argument. It has not been independently reviewed or checked in Lean. The finite control in the companion tests the sign-swap construction, not the entire reconstruction. No priority claim is made.

Run **python3 rotation_patterns.py** with Python 3.10+ and assertions enabled. The [pattern check](rotation_patterns.py) computes fixed directions by direct matrix application for binary and ternary central ranks two. It checks the signed dimension formula on the intersection closure and the recovery of the central binary rows and line multiplicities. The three tests use respectively 300, 366 and 404 distinct intersections. These are finite checks of Sections 1–3.
