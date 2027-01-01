# Experiment 017 · The axis bound

For at least eight distinct real anchors, a curve presented by the distance coordinates with genus at most one satisfies q = 0 in the axis lift. See axis_complete in [Trace017](Trace017.lean). The lift and presentation hypotheses are the ones used in [PartB](Geometry017.lean). The theorem signed_complete gives its forward implication.

## Why a double pole exists

Fix any closed point p. By eventual_poles choose a function x whose sole pole has order m greater than two. Write F for ℂ(x) and K for the function field of the curve.

1. [ZOrder017](ZOrder017.lean) proves the minimum-order test for finite sums and computes simultaneous orders of rational functions at the zeros of a parameter.
2. [Apery017](Apery017.lean) chooses bᵢ of least available pole order wᵢ in each residue class i modulo m, with no other poles. The orders of nonzero F-multiples are distinct across classes. Leading term cancellation and denominator clearing give an F-basis of K.
3. [Trace017](Trace017.lean) takes the trace-dual elements yᵢ. The i-th coefficient of 1/yᵢ is Tr(1) = m. The minimum-order test gives ordₚ(yᵢ) ≥ wᵢ. Moreover Tr(yᵢ f) is regular away from p whenever f is.
4. At a finite fibre over c, choose jets of orders 0 through eᵣ−1 at each point r, vanishing to order at least e elsewhere in the fibre, where eᵣ is the order of x−c. The principal degree formula gives m jets in total. The local minimum test proves independence and computes the diagonal of multiplication modulo the fibre. For g regular there, the residue of Tr(g) is the sum of the values g(r) weighted by eᵣ.
5. If yᵢ(x−c) had nonpositive order at q in that fibre, choose g a unit at q vanishing sufficiently elsewhere so z = g/(yᵢ(x−c)) is regular throughout the fibre. The trace formula gives nonzero residue for Tr(g). Clearing poles of z outside this fibre by a denominator that is a unit at q shows Tr(yᵢ z) is regular at q. Multiplication by x−c gives a contradiction.
6. Consequently yᵢ dx is regular away from p and also at p if wᵢ > m. In the absence of a sole double pole there is no sole simple pole either, by squaring. Then w₁ and w₂ both exceed m. The two forms would be proportional by the genus bound, contradicting the trace-dual coordinate identities. Thus a sole double pole exists at every closed point.

The earlier double-pole reduction now applies without an extra existence hypothesis. For PartA, graph_both_vary proves that neither projection is constant. The two varying projections are classified later, in [Disc017](Disc017.lean) and [Complete017](Complete017.lean). See the [outline](Disc.md). [Converse017](Converse017.lean) proves the converse of PartB. The [audit](TraceAudit.txt) records signatures and axiom dependencies.
