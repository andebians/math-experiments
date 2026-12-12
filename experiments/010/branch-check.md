# One branch and an ambiguous attachment

Experiment 010 · 12 December 2026 · Finite examples for [the branch argument](branches.md)

Run **python3 branches.py** from this directory with Python 3.10+ and assertions enabled. The [checker](branches.py) imports the residues from [nine.py](nine.py).

## A group with a genuine branch

In $S_3$ times a central cyclic group of order 2 times a central cyclic group of order 7, the order-2 elements split into the central involution and the six lifts of transpositions. The two order-3 elements commute with the former only. All six elements of order 7 commute with both classes of involutions and with the order-3 elements. The two involution classes therefore exhibit strict inclusion of neighbourhoods.

There are four classes in three families. Each family has a unique nonempty attachment key. The three tests (28,36), (21,36), (21,28) consequently suffice for comparisons with another group of exponent 42 satisfying the same bound on branching. The checker builds the graph by multiplication and verifies the class and key counts. This is a check of the hypotheses on one group.

## Two abstract systems with a single branch

The next example tests the limit of the attachment method. Use two disjoint paths A–B–C–D, one per row, of colours 2,3,7,2 respectively. Add a leaf F of colour 3 next to A in row zero only. Replace each letter by a set of vertices of the given size and each edge by every edge between its two sets.

| Row | A | B | C | D in X | D in Y | F |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 7 | 2 | 6 | 3 | 9 | 6 |
| 1 | 7 | 2 | 6 | 9 | 3 | 0 |

Only A in row zero touches two classes of the same colour. F has strictly smaller neighbourhood than B. The two B classes have identical attachment keys, since every B vertex sees seven involutions and six vertices of colour 7. The local divisibility test of Section 1 holds at the branch. Even the fixed-point-free action counts at B and C are compatible with this pattern: at B the two sizes 7 and 6 are multiples of 7 and 2 respectively, and at C the sizes 2 and 3 (or 9) are multiples of 2 and 3 respectively. These are necessary local numerical conditions only.

Partition each colour-$p$ set into packets of size $p-1$ coordinated by the nonzero scalars modulo $p$. States are the empty face, single vertices and edges. Power $t$ multiplies the scalar of each endpoint by $t$ in its field, deleting it when the result is zero. This gives 1 empty state, 48 singleton states and 166 edge states. The operations compose by multiplication of exponents, as in the [earlier control](nine.md).

For a given pair the checker keeps the A and F rows fixed, exchanges the D rows, and tries the four possible independent row matches for B and C. On an edge packet the endpoint identification is constrained exactly when one of the requested powers projects the edge onto that single endpoint. Pair the edge packets by their two colours and the required images of the constrained endpoints. Keep the scalar entries. For all 861 pairs the program finds a bijection and checks the two equations on every state, including powers with composite exponents.

No common bijection exists for 21, 28 and 36. These three maps are the individual projections. Their images identify the singleton colours and their joint incidence recovers the entire graph. Its connected components have sizes 24 and 24 in X, versus 18 and 30 in Y, counting singleton states. Thus the apparent freedom to exchange the ends of the paths is real for the abstract systems.

These are **not** group examples. A group of order 215 cannot have elements of order two. In particular this computation does not decide whether the ambiguity can survive the global constraints on centralisers in finite groups.
