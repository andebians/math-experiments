# Exhaustive census at exponent 42 through order 335

The census uses no group catalogue. This note justifies the generators of [census.py](census.py). The proof of coverage is mathematical. Only the finite table checks and pair comparisons are delegated to the program. Run **python3 census.py** with assertions enabled (Python 3.10+).

## 1. Orders and elementary tools

Cauchy's theorem and Lagrange's theorem imply that the order is a multiple of 42 with no prime outside 2, 3 and 7. Below 336 this leaves exactly 42, 84, 126, 168, 252 and 294. The Sylow subgroups here are elementary abelian. This follows from exponent two at 2 and the order bound of a prime squared on each odd Sylow subgroup.

We give details of two standard arguments used below.

* **Splitting.** A normal elementary abelian Hall subgroup V has a complement. For quotient Q take a section fixing the identity and let c(g,h) in V be its additive factor set, so the product of lifts is c(g,h) times the lift of gh. Associativity gives c(g,h) + c(gh,k) = g c(h,k) + c(g,hk) for the conjugation action. Averaging over k in Q is allowed since its order is invertible on V. With b(g) the average of c(g,k) this gives c(g,h) = b(g) + g b(h) − b(gh). Correcting the lifts on the left by −b(g) gives a homomorphic section.
* **Transfer.** A self-normalising elementary abelian Sylow subgroup P has a normal complement. Use representatives t of the left cosets tP and write gt = t' u(g,t). The product of the u(g,t) in P is a homomorphism by the permutation of the cosets. For x in P each orbit of length p contributes 1 since x has order dividing p. Each fixed coset contributes x itself. Indeed if y is the conjugate of x by t (meaning the conjugate obtained as t inverse times x times t) in P, both P and the conjugate of P by t are Sylow subgroups of the centraliser of y. Conjugating one onto the other within this centraliser gives a normaliser element carrying x to y, so x = y. The transfer on P raises to the index of P, an automorphism. Its kernel is the desired complement.

## 2. When the Sylow 7-subgroup is normal and cyclic

Sylow counting forces normality except possibly at 168 and 252. At 252 the alternative is 36 Sylow subgroups of order seven. Each would be self-normalising. Transfer would give a normal complement of order 36. An element of order seven normalises a Sylow 3-subgroup of that complement, since there are at most four. It centralises it since GL(2,3) has order 48, contradicting self-normalisation.

With a normal cyclic Sylow 7-subgroup we have a semidirect product by a complement Q of order 2^a times 3^b. The pairs (a,b) are (1,1), (2,1), (1,2), (3,1), (2,2). The action is a character into the units modulo seven.

**Normal Sylow 3-subgroup in Q.** Split Q over that subgroup. The binary complement acts on the ternary vector space by simultaneously diagonalizable involutions. Record b sign characters with repetition on the binary space and an additional distinguished sign for its action on the cyclic group of order seven. Changing binary basis acts by the full linear group on the dual space. Sorting and minimising over this group covers the possibilities. A character of the ternary subgroup into the order-three units must vanish on all nontrivial sign spaces. On the trivial space a change of basis reduces it to zero or the first coordinate. The code uses doubling for the latter. These are the diagonal models.

**Four Sylow 3-subgroups in Q.** The action on them is transitive with kernel in a normaliser. Its image has order divisible by three, since otherwise the kernel would contain a normal Sylow 3-subgroup (the normaliser has order |Q|/4 and its Sylow 3-subgroup is normal). The image in the symmetric group of degree four therefore has order 12 or 24. Order 24 is excluded by the exponent. The image is the alternating group A4. For order 12 we have A4 itself. For order 24 the inverse image of the Klein four is elementary abelian of order eight, with order-three action splitting as a fixed line and the irreducible plane. This gives A4 times C2. For order 36 the kernel has order three and is central since A4 has no quotient of order two. The inverse image of the Klein four is then the product of the central kernel and a unique Sylow 2-subgroup. Splitting over that normal binary plane gives an action of the elementary abelian group of order nine through a cyclic group of order three. This gives A4 times C3.

The character on A4 factors through its cyclic abelianisation. Inversion there is induced by an odd permutation. The possible extra C2 has a free choice of sign. When the extra C3 acts nontrivially, normalise its generator and absorb any contribution of A4 by the automorphism multiplying the extra coordinate by a homomorphism from A4. This explains the skipped parameter in the A4 case.

## 3. The exceptional order 168

Here the number of Sylow 7-subgroups may be eight. We show solvability without a simple-group classification. A simple group in this case could have 1, 3, 7 or 21 Sylow 2-subgroups. The first two are impossible by normality or the permutation action, and 21 is excluded by transfer. For seven, simplicity would embed the group into the alternating group on seven letters. An elementary abelian group of order eight cannot act faithfully there. Its nontrivial orbits have size two or four. Each orbit contributes at most one or two independent binary dimensions respectively since a transitive abelian action is regular modulo its kernel. To reach three dimensions requires three pairs or a four and a pair. In either case the image on these orbits must be the full product and contains a single transposition.

Every group of order properly dividing 168 is solvable. A proper divisor involving all three primes is 42 or 84, with normal Sylow 7-subgroup. For divisors involving 7 and just one other prime use Sylow counting. The only exception to forced normality of a Sylow subgroup of order seven is 56 with eight such subgroups, where 48 nonidentity elements of order seven leave room for a unique Sylow 2-subgroup. For divisors of 24 use a normal Sylow 3-subgroup or the action on four such subgroups, with kernel of order at most two. This proves solvability.

Take a minimal nontrivial normal subgroup, elementary abelian by solvability. It cannot have order seven. If its order is two or four, the order-seven action is trivial and the quotient has normal Sylow 7-subgroup. Its preimage then has a unique Sylow 7-subgroup, impossible. If the minimal subgroup has order three, the quotient of order 56 must still have eight Sylow 7-subgroups, since a normal one lifts to a normal subgroup of order 21 with a unique Sylow 7-subgroup. The quotient has a normal Sylow 2-subgroup by counting. Its order-seven subgroup acts nontrivially on this binary space of dimension three, hence irreducibly since dimensions one and two admit no factor seven in their linear group orders. The commutators therefore generate the binary space, so the quotient has no quotient of order two. Thus the minimal ternary subgroup is central. The preimage of the binary space is a direct product with this central subgroup and has a unique Sylow 2-subgroup. In all cases a normal elementary abelian subgroup of order eight results.

Split over it. The complement of order 21 acts by a nontrivial order-seven matrix and a normalising element of order dividing three. Identify the module with the field of eight elements using irreducibility. After changing the generator of order seven its action is multiplication by a primitive element. Its centraliser consists of the seven nonzero scalar multiplications, as any commuting linear map is determined by the image of 1. Normalising conjugations act by field automorphisms because they preserve the algebra generated by the multiplication operator. Thus the order-three action is trivial or, after inversion and a scalar basis change, squaring. Indeed a scalar times squaring is conjugate to squaring. These are the two Singer models.

## 4. Order 294

The Sylow subgroup of order 49 is normal, so split over the two-dimensional translation module over the field of seven elements. The complement of order six is cyclic or S3. In the cyclic case diagonalise a generator. Record two exponents of the primitive scalar 3 modulo seven, i.e. exponents taken modulo six. Sort and identify simultaneous inversion. This yields 13 models. In the S3 case diagonalise a three-cycle. A transposition interchanges the two nontrivial eigenspaces. If both are absent the transposition has three possible eigenvalue multisets. Otherwise take a vector and its transposed image as basis for the two eigenlines. This gives the fourth model. The code writes the cyclic coordinate as 4i + 3j modulo six for residues i modulo three and j modulo two.

## 5. Certificates and limits

For each multiplication table the program checks the identity, left translations, associativity on generators in the first slot and the exact exponent. The set of first arguments satisfying associativity is closed under products by two successive applications of the identity (ab)x = a(bx). It suffices to test a generating set.

For a tested exponent pair (s,t) form the multiset of nonzero fibre sizes of the map sending g to its two powers. Every simultaneous witness preserves it. A difference in any of the nine histograms rejects the pair of groups. Equality alone is never used to accept. For each comparison, the program also checks that equality of the nine histograms agrees exactly with equality of the four counts of solutions to $x^d=1$ for $d=2,3,6,7$, and independently with equality of the multisets of class sizes labelled by colour and degrees. Each solution count is a fixed-point count for the single power $d+1$. For every survivor the program matches weighted equal-neighbourhood classes, then generator sets, then commuting products. It verifies the resulting permutation directly for every point and all 42 residues.

| Order | Models | Pairs | Rejected | All-power matches |
|---:|---:|---:|---:|---:|
| 42 | 6 | 15 | 15 | 0 |
| 84 | 9 | 36 | 36 | 0 |
| 126 | 10 | 45 | 45 | 0 |
| 168 | 13 | 78 | 78 | 0 |
| 252 | 19 | 171 | 171 | 0 |
| 294 | 17 | 136 | 133 | 3 |
| Total | 74 | 481 | 478 | 3 |

The three matches compare exponent multisets (1,1) with (1,5), (1,2) with (1,4), and (2,2) with (2,4) in the cyclic-complement case. These are distinct even up to simultaneous inversion. A group isomorphism must match the characteristic translation subgroups and intertwine the quotient actions up to a generator change, so none is a group isomorphism. All other pairs are separated by power data. Together with coverage this proves that the list contains no duplicates.

The upper endpoint 335 is the last order before the next admissible multiple, 336. There is no search claim beyond this range. This is a direct enumeration, not an independent GAP or SmallGroups cross-check.
