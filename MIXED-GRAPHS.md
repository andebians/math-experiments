# 011, 012 and 014 · Two powers with a prescribed mixed-prime graph

16 December 2026 · AI-assisted proof draft. No independent verification or novelty claim. This combines the [marker family](MARKERS.md), the [mixed-prime graph](experiments/004/mixed-primes.md) and [coprime reconstruction](experiments/004/hall-pair.md).

## Result and scope

A pair of distinct primes is mixed if there exist both commuting and noncommuting pairs of nonidentity elements of the respective prime-power orders. Let $R$ be any finite set of odd primes containing a prime $q\ge7$. Give $R$ any simple graph $J$. Add a new vertex 2 adjacent to every vertex of $J$ to obtain the cone over $J$.

**Claim.** There is an equal-order family of split extensions with elementary abelian Sylow subgroups, all with this cone as mixed-prime graph, such that

* all individual power graphs agree up to separate relabellings,
* a common relabelling for $2$ and $V=\prod_{r\in R}r$ exists between two members exactly when the groups are isomorphic,
* the number of isomorphism types is $N(q,m)$ from [011](MARKERS.md) for any chosen $3\le m<q$.

For $m=3$ there are at least two types since affine maps preserve the midpoint relation distinguishing $\{0,1,2\}$ and $\{0,1,3\}$. Take $J$ complete to obtain arbitrarily large chromatic number with a strict one-to-two distinction. This concerns a specified family. The positive theorem in 014 would give the two-power test against the larger class with matching factor orders. The proof here works within the family independently of 014.

## Cancellation for a fixed list of powers

For finite groups $G,H,K$ and any fixed finite list of exponents, suppose $G\times K$ and $H\times K$ are isomorphic as sets with the listed unary operations. Then so are $G$ and $H$.

Indeed for any finite set $T$ with the same list of labelled operations, count operation-preserving maps from $T$. Counts multiply on direct products, and the count into $K$ is positive because the constant identity map works. Division gives equal counts into $G,H$. Recover injective counts by induction on $|T|$. Partition all maps by their kernel equivalence relation. Each relation compatible with the operations contributes the injective count from its quotient. All non-discrete quotients are smaller. Taking $T=G$ yields an injection into $H$ by comparison with the identity. The cardinalities agree, and a bijective homomorphism of unary systems has an operation-preserving inverse.

No coprimality is needed for cancellation. In particular, adjoining the same direct factor cannot hide separation for a fixed pair of powers.

## Prescribing the graph

Set $F=\mathbb F_{2^{\varphi(V)}}$ so $V$ divides $|F|-1$. Use the marker group $G_D$ over $F$ with complement $\mathbb F_q^3$. Build an auxiliary group $K$ as the direct product of:

1. a central $C_2$,
2. one factor $F^+\rtimes C_r$ for each vertex $r$ of $J$,
3. one factor $F^+\rtimes C_{rs}$ for each edge $\{r,s\}$ of $J$.

Each cyclic complement acts through a multiplicative subgroup of the indicated order. Form $P_D=G_D\times K$. All kernel factors combine into an elementary abelian 2-group. The complement is abelian of exponent $V$ with elementary abelian Sylow subgroups. Its order and the kernel order are independent of $D$.

The central involution and the nontrivial scalar actions make every pair $2,r$ mixed. Within an edge factor, choose scalars $a,b$ of orders $r,s$. The affine maps $x\mapsto ax$ and $x\mapsto bx$ commute. Replacing the latter by $x\mapsto bx+(1-b)$ preserves its order by translation conjugacy, but the two composites at zero now differ by $(a-1)(1-b)\ne0$. For a nonedge no direct factor contains both odd primes, so elements of the respective primary orders commute coordinatewise. This gives exactly the desired graph.

## Which powers separate?

Individual witnesses on $G_D$ extend by the identity on $K$. A common witness for the two powers on $P_D,P_E$ descends by cancellation to a witness on the marker factors. These have exponent $2q$. Since $V$ is odd and divisible by $q$, it equals $q$ modulo $2q$. The two maps on the marker factors are therefore exactly the test in 011. The affine classification makes $D,E$ equivalent, and the resulting group isomorphism extends across $K$.

The mixed-prime colouring bound can consequently exceed the number of required powers by arbitrarily much on these families. A large clique alone cannot force a third power. The unrestricted question about agreement for every pair remains open.

## A smaller concrete check

For $R=\{3,7\}$ take $F=\mathbb F_{64}$ since $21\mid63$. With $J$ the single edge and $m=3$, the group order is $2^{121}3^2 7^5$ (17 marker coordinates, three auxiliary field coordinates, one central involution). The graph is a triangle. Removing only the edge factor gives the path $3$–$2$–$7$. In both cases the same pair $(2,21)$ separates the two marker orbits. The following Python 3 check verifies the affine witnesses in the edge factor using the polynomial $x^6+x+1$. It does not enumerate the product groups.

```python
def mul(a,b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67
    return z

powers = [1]
for _ in range(63):
    powers.append(mul(2, powers[-1]))
if len(set(powers[:-1])) != 63 or powers[-1] != 1:
    raise ValueError("field generator")
a,b = powers[21], powers[9]
A = lambda x: mul(a,x)
B = lambda x: mul(b,x)
C = lambda x: B(x ^ 1) ^ 1

def order(f):
    perm = list(range(64))
    for i in range(1,64):
        perm = list(map(f,perm))
        if perm == list(range(64)):
            return i

if [order(f) for f in (A,B,C)] != [3,7,7]:
    raise ValueError("orders")
if any(A(B(x)) != B(A(x)) or A(C(x)) == C(A(x)) for x in range(64)):
    raise ValueError("commutation")
print("orders 3, 7, 7 and both commutation tests passed")
```
