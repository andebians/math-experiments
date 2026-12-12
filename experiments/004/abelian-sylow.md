# Separating pairs with elementary abelian Sylow subgroups

Research addendum to [Experiment 004, revision 2](note.tex), 12 December 2026.
This gives a negative answer to the first question in its Open questions section. The proof is independent of the classification of finite groups. It uses the commuting-primary-components idea of the note. No priority claim or Lean verification is made for this addendum.

## Statement

Let $q\ge7$ be prime and $Q$ a prime power of characteristic $p$ with $q\mid Q-1$. Put $n=2q+3$. There are groups of order $Q^n q^3$ of the form

$$G_D=(\mathbb F_Q^n,+)\rtimes(\mathbb F_q^3,+)$$

whose individual power maps are conjugate by permutations for **every** integer exponent ($\sim_5$), yet no single bijection works for all powers ($\not\sim_2$). Even the two powers $p,q$ have no common intertwining bijection. Both Sylow subgroups are elementary abelian. Examples include $2^{51}7^3$ and the odd order $29^{17}7^3$. The choice $Q=8^m$, $q=7$ gives infinitely many orders.

## A graph that controls the power maps

Consider any finite group of exponent $pq$ for distinct primes. Make a bipartite graph with all elements of order $p$ on the left and all elements of order $q$ on the right. Join commuting pairs. Each edge $(a,b)$ represents exactly one element $ab$ of order $pq$, and every such element occurs exactly once by primary decomposition. The identity is separate.

For a fixed exponent $t$ the two degree multisets, one on each side, suffice to determine its functional digraph.

* If $pq\mid t$, the map is constant. If $t$ is a unit modulo $pq$, each order $d>1$ contributes cycles of length the multiplicative order of $t$ modulo $d$. The graph counts determine the numbers of elements of each order.
* If $p\mid t$ and $q\nmid t$, the left side goes to the identity. On the right, powering permutes vertices in cycles of the same length. Degree is constant along each cycle since nonidentity powers generate the same subgroup. Each edge over $b$ maps to $b^t$, contributing one leaf. Thus the counts by degree give the counts of decorated cycles, even when some cycles are fixed points. Interchange the sides for the other case.

In contrast, a bijection intertwining both $p$ and $q$ must preserve the whole bipartite graph. The identity is the unique common fixed point (its order divides $pq$ and both $p-1,q-1$). The two sides are the nonidentity kernels of the power maps. The two primary projections are positive iterates of these maps by Fermat's theorem. A pair is adjacent precisely when it is the pair of projections of some element.

## Constructing the action

Choose an element $\zeta$ of order $q$ in the multiplicative group of the field of size $Q$. Let $D$ be a three-element subset of $\mathbb F_q$. Use the following distinct projective columns as coordinates of $A=\mathbb F_Q^n$.

$$X_i=(1,0,i),\qquad Y_j=(0,1,j),\qquad Z_d=(-1,1,d),$$

where $i,j\in\mathbb F_q$ and $d\in D$. On coordinate $v$, an element $b\in B=\mathbb F_q^3$ acts by multiplication by $\zeta^{b\cdot v}$. This defines the indicated semidirect product. Its exponent is $pq$ since the quotient and kernel have exponents $q$ and $p$, respectively.

Every left vertex is a nonzero vector of $A$. For $b\ne0$ write $L_b$ for the selected columns on the line $b\cdot v=0$. The $q$-th power of $(u,b)$ is $q$ times the restriction of $u$ to $L_b$, extended by zero elsewhere, by geometric summation. Thus precisely $Q^{n-|L_b|}$ lifts have order $q$. Each commutes with exactly those nonzero vectors supported on $L_b$. For every projective line $L$ we therefore get

$$w_L=(q-1)Q^{n-|L|}$$

right vertices of degree $Q^{|L|}-1$, writing $L$ also for its selected columns. Empty intersections are counted with multiplicity.

## Why degree counts forget the positions

The columns lie on three lines through the unselected point $(0,0,1)$. These lines contain $q,q,3$ selected points. The other $q-2$ lines through that point contain none. Every remaining line joins some $X_i$ and $Y_j$, and contains $Z_d$ exactly when $j-i=d$. There are $3q$ such triples and $q(q-3)$ pairs. These numbers determine the right degrees independently of $D$.

A nonzero vector with support $S$ has degree $\sum_{L\supseteq S}w_L$. For a singleton in either long row, the incident line sizes are $q$ once, 3 three times and 2 exactly $q-3$ times. At a $Z_d$ all $q+1$ sizes are 3. Each singleton gives $Q-1$ vectors. Supports of size at least two lie on at most one line. Each line of size $s$ contributes $Q^s-1-s(Q-1)$ such vectors of degree $w_L$. The remaining vectors have degree zero. This proves equality of the left degree multisets as well, hence $\sim_5$.

## Why simultaneous powers recover the positions

In the bipartite graph the inclusion-maximal nonempty neighbourhoods of left vertices are exactly the singleton-support neighbourhoods. A larger support gives a subset of any one of its singleton neighbourhoods, strictly smaller since there is a line through one column missing another and every line has a lift. Distinct singleton neighbourhoods are incomparable for the same reason. Identifying equal maximal neighbourhoods recovers the columns. For each right vertex, record which of these neighbourhoods contain it. This recovers exactly the selected line intersections.

The two size-$q$ intersections recover the long rows, possibly interchanged. Their complement recovers the three markers. For each marker the transversal triples give the matching $i\mapsto i+d$. Suppose a graph isomorphism takes the configuration for $D$ to that for $E$. If it swaps the rows, relabel the target by swapping rows and negating markers, replacing $E$ by $-E$. There are now permutations $f,g$ of the field and a bijection $h:D\to E$ with

$$g(i+d)=f(i)+h(d).$$

Subtracting for two distinct markers gives $g(x+d-e)-g(x)=h(d)-h(e)$ for every $x$. Since $q$ is prime, the nonzero step generates the additive group. Thus $g$ is affine with nonzero slope, and substitution makes $h$ the restriction of an affine map. Negation is affine too.

Finally take $D=\{0,1,2\}$ and $E=\{0,1,3\}$. The first contains a midpoint of its other two members, the second does not for any prime $q\ge7$ (the three possible discrepancies are $4,1,5$ up to sign). This property is affine invariant. No side-preserving isomorphism exists, proving the claim.

## Reproduction and scope

Run **python3 check_abelian.py** with assertions enabled. The [checker](check_abelian.py) computes lines by dot products for $q=7,11,13$, checks the matching description and disjoint affine orbits, and for $q=7$ compares both degree histograms directly over all $2^{17}-1$ nonempty supports with their multiplicities at $Q=8,29$. It does not enumerate the groups. The proof above handles all parameters. These examples leave the earlier special case with complement an elementary abelian 2-group open.
