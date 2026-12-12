# A family where the chosen pair of exponents matters

Experiment 004 · 12 December 2026 · Follow-up to [nonabelian complements](dihedral.md)

## Result

For every $k\ge2$ there are $\lfloor k/2\rfloor+1$ groups of the same order $36\cdot7^{2k}$ such that

* for **every** individual integer exponent their power maps are isomorphic,
* even the two exponents **35 and 36** have a common intertwining bijection for every pair of these groups,
* **2 and 3** admit no common intertwining bijection for any two distinct groups in the list.

In fact the first two assertions follow from two explicit bijections per group pair that between them cover all integer exponents. In the notation of [revision 2](note.tex), we get unboundedly many distinct $\sim_5^{(2)}$ classes in a single $\sim_5$ class as the order grows. This does not give a gap between $\sim_5^{(2)}$ and $\sim_2$. It rules out extending the specific 35,36 test to this action. The rotation subgroup acts nontrivially, outside the hypothesis of the earlier theorem.

## Construction

Let $B=S_3\times C_2\times C_3$. Write elements as $h=(r,s,l,c)$ with $r,c$ modulo three and $s,l$ modulo two. The first two components multiply by $(r,s)(a,b)=(r+(-1)^sa,s+b)$. Put $\omega=2$ in $\mathbb F_7$, of order three. On a plane use

$$R=\operatorname{diag}(\omega,\omega^{-1}),\qquad J(x,y)=(y,x).$$

Choose $k$ signs $\epsilon_i\in\{1,-1\}$. On plane $i$ let $h$ act by

$$(-1)^l\omega^{\epsilon_i c} R^r J^s.$$

This is an action since $JRJ=R^{-1}$. Let $A$ be the sum of these planes and form $G=A\rtimes B$. Use $m=0,\ldots,\lfloor k/2\rfloor$ minus signs. Reordering planes and reversing all signs (invert the final $C_3$) give group isomorphisms. Below we recover the unordered pair $\{m,k-m\}$ from just the two power maps 2 and 3.

## Two witnesses covering all powers

Compare any two sign lists. In each changed plane let $P$ interchange the axes on vectors lying on either coordinate axis and fix all other vectors. Use the identity on unchanged planes. The resulting bijection of $A$ commutes with scalar multiplication. Write $W$ for the **linear** swap $J$ on each changed plane and identity elsewhere. Denote fixed spaces by $F_h,F'_h$.

Use the [coset coordinates](dihedral.md) $[h,u,z]=((1-h)u+z,h)$ with $u\in A/F_h$ and $z\in F_h$. For every integer $t$,

$$[h,u,z]^t=[h^t,u\bmod F_{h^t},tz].$$

Here are the relevant fixed spaces, plane by plane.

* For $s=1$ the reflection has eigenvalues $1,-1$ before the scalar twist. For $c\ne0$ the fixed space is zero. For $c=0$ it is a line of nonzero finite slope, unchanged by $P$.
* For $s=r=0$ the action is scalar, and the fixed space is full or zero independently of the sign.
* For $s=0,r\ne0$ (called a rotation below), $l=1$ gives zero fixed space. For $l=0$ the fixed space is zero when $c=0$ and a coordinate axis otherwise. Changing the sign swaps the two axes.

Thus $P(F_h)=F'_h$ always. The first witness sends

$$[h,u,z]\longmapsto[h,W_hu,Pz],$$

using $W_h=W$ on rotations and identity otherwise. This is well-defined on each quotient since $W_h F_h=F'_h$. It intertwines all powers with $3\nmid t$ and all multiples of 6. Indeed nonrotations remain nonrotations, rotations stay rotations if $3\nmid t$, and for $6\mid t$ the target coset is trivial. This covers both 35 and 36.

For the second witness change $W_h$ to the identity on rotations with $l=1$. Their fixed space is zero. This witness works for every multiple of 3. A rotation then loses $r,c$, and for $l=0$ the resulting coset is trivial. For $l=1$ the maps of the source and target cosets are both induced by identity. Nonrotations cause no change. This proves the two positive assertions, including negative and zero powers.

## What squares and cubes see

The exponent divides 42. The 36th power projects onto the 7-component and is a composition of squares and cubes. Its only common fixed point with both given maps is the identity. A simultaneous witness identifies the fibre over the identity, consisting of the elements of order dividing six. Within this fibre the nonidentity kernels of the square and cube maps give the two sides of a bipartite graph. Edges join commuting involutions and order-three elements. Adjacency is equivalent to simultaneous occurrence as the cube and fourth power of a single element of this fibre, by primary decomposition.

Over a complement element $h$ of order two or three, elements of that same order correspond to the affine cosets $u+F_h$. Two vertices are adjacent precisely when the complement elements commute and the cosets meet. Indeed these cosets are the fixed point sets of the affine actions. Commuting affine maps of these orders have a common fixed point by averaging an orbit of the group they generate (order dividing six). Conversely a common fixed point conjugates both into the same complement.

Set $Q=7^k$ and write $A=X\oplus Y$ by grouping the first and second coordinates of each plane. Thus $|X|=|Y|=Q$. The following table gives the complete list. A rotation in the last two rows has $r\ne0,s=l=0$.

| Side | Complement type | Number of vertices | Degree |
|---|---|---:|---:|
| 2 | central involution $l=1$ | $Q^2$ | 8 |
| 2 | reflection with either $l$ | $6Q$ | $2Q$ |
| 3 | central $c\ne0$ | $2Q^2$ | 7 |
| 3 | rotation with $c=0$ | $2Q^2$ | 1 |
| 3 | rotation with $c\ne0$ | $4Q$ | $Q$ |

To check the table, the first row consists of points and each point lies in one coset for each of the eight nonidentity order-three types. Reflections commute only with the two central order-three types on the opposite side. Each reflection coset contains $Q$ points. Central order-three points see one vertex of each involution type. Rotations commute only with the central involution on the opposite side, so the degree is the size of their fixed space.

For $k\ge2$ the degrees distinguish the rows within each side. This recovers the $Q^2$ points of the first row. Each degree-seven vertex identifies a point by its unique first-row neighbour. The points obtained in this fashion from neighbours of any reflection vertex give its entire affine coset. The last row gives affine cosets directly by its first-row neighbours. Ignore duplicate sets. Within each of the resulting two families, distinct directions are complementary, so cosets of different directions meet in one point and distinct cosets of one direction are disjoint. Hence parallel classes are intrinsic.

## Recovering the sign count without assuming linearity

The six reflection directions in $X\oplus Y$ are the graphs $y=ax$ for $a\in\mathbb F_7^\times$. Indeed the slopes are $\pm\omega^{-r}$. The other two directions are complementary coordinate selections, one choosing the first coordinate on the plus planes and the second on the minus planes, the other making the opposite choices.

Order any three distinct reflection directions. A common invertible two-by-two scalar change of coordinates on every plane sends these three slopes to $0,\infty,1$ respectively. Such a change exists by choosing the first two directions as a basis and rescaling to make the third diagonal. The original slopes $0,\infty$ become two distinct finite slopes $a,b$ since neither was selected. Each of the two extra directions now has a diagonal slope matrix with eigenvalues drawn from $a,b$ and multiplicities $m,k-m$ in some order, permitting multiplicity zero.

Suppose an incidence isomorphism existed. Normalise the ordered triple and its image separately as above and translate to fix the origin. Preserving the first two parallel classes forces a point map $(x,y)\mapsto(f(x),g(y))$. Preserving the diagonal through zero gives $f=g$. Preserving every parallel translate of that diagonal gives $f(x+d)-f(x)=f(d)$ for all $x,d$. Thus $f$ is additive and hence linear over the prime field. The two additional slope matrices must consequently match up to conjugacy and exchange. Their unordered eigenvalue multiplicities, with a zero appended for a scalar matrix, recover $\{m,k-m\}$. This proves separation.

## A control and reproducibility

If the central involution acts trivially instead, deleting $(-1)^l$ in all planes, the **first** witness works for all powers. Whenever a rotation loses its rotation part, the surviving complement acts trivially and the target coset is trivial. Thus the central involution acting by negation makes a real difference.

Run **python3 rotation_check.py** with assertions enabled. The [checker](rotation_check.py) uses ordinary semidirect multiplication and checks the proposed bijections on all 86,436 elements for $k=2$ against powers 35,36 in the active example and 2,3,7 in the control. It reconstructs the two active incidence graphs by coset intersection, verifies both degree tables (48,020 edges each) and checks the normalised slopes. The general separation and coverage proofs above are conventional arguments, without independent review, Lean verification or a priority claim.
