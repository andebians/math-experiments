# Experiment 017 · A single double pole

## Main result and limits

Let C be a smooth proper integral curve of relative dimension one over ℂ. Use the project's definition of genus as the rank of compatible Kähler differentials on affine opens. If this genus is at most one and x has a pole of order exactly two at a closed point p with no other poles, then there is a function with a pole of order exactly three at p and no other poles. The function x need not generate the function field. No plane equation is assumed.

[GapDouble017](GapDouble017.lean) proves triple_of_double, vector_double and axis_double. The last theorem concludes q = 0 for the distance equations with eight or more distinct real anchors and the original presentation assumptions. The auxiliary double-pole function can be different from the axis coordinate. [DoubleBound017](DoubleBound017.lean) excludes either graph projection being constant under the same pole and genus assumptions.

**Open.** For each curve of genus at most one, prove there is a point p with dim L(2p) ≥ 2. This statement is DoublePoleGoal. It is equivalent to the earlier GapGoal. The reduction does not establish it or the full classification of moving graph pairs.

## From local differentials to the project's genus

[Inject017](Inject017.lean) proves injectivity of the map from affine differentials to the generic fibre on nonempty affine opens of a smooth curve. Smoothness gives a projective differential module and hence torsion freeness. Empty opens have only the zero differential. Maximal ideals of affine coordinate rings give closed points of the curve.

A rational differential ω passes the local test at p if ω = a df with a and f regular at p. [Denom017](Denom017.lean) clears denominators on an affine open containing p. Writing a = r/s and f = u/v gives the identity

    s v² ω = r (v du − u dv).

The denominator lies outside the maximal ideal for p. If the test holds at every closed point, the ideal of denominators on each affine open is contained in no maximal ideal. Thus it contains 1. [Glue017](Glue017.lean) lifts ω on each affine open, with compatibility forced by injectivity.

[LocalDiff017](LocalDiff017.lean) constructs a derivation taking a local parameter to 1 and preserving the stalk. It tests regularity by the coefficient of the parameter differential. [Global017](Global017.lean) proves the converse by induction on the span of exact differentials. The theorem global_iff identifies everywhere regular rational differentials with unique compatible global families. In particular, if ω is nonzero and both ω and xω pass the test everywhere, genus at most one forces x to be constant.

## Why a double pole gives a triple pole

1. [Odd017](Odd017.lean) starts from an inverse parameter at p. Clear all other poles by multiplying by powers of x−c, choosing c to be the residue of x at the unwanted pole. This increases the pole order at p by an even number each time. Choose a function y of smallest odd sole pole order n.
2. [Quadratic017](Quadratic017.lean) cancels leading terms to write y² = A(x) + B(x)y, where B(x) has pole order strictly below n. Even orders use powers of x. Odd orders at least n use a power of x times y. Smaller positive odd orders are excluded by minimality.
3. [Branch017](Branch017.lean) replaces y by y−B(x)/2, retaining order n and making its square a polynomial in x. When n ≥ 5 and y vanishes at q away from p, let c be the residue of x at q. Every point of that fibre is a zero of y. If y/(x−c) were regular away from p, its odd pole order n−2 would contradict minimality. Thus some point of the fibre has order of x−c strictly larger than the positive order of y. The degree bound of two makes this point unique, with orders two and one respectively.
4. [Double017](Double017.lean) checks dx/y and x dx/y at every point for n ≥ 5. At the zeros just described, dx vanishes to order at least one. At p, dx has pole order at most three, and multiplication by x adds two at most. The two forms are therefore regular everywhere. Their ratio x is nonconstant, contradicting the genus bound.
5. The least odd pole order is one or three. In the first case cubing a function with sole simple pole gives the triple pole. The earlier [pole-order construction](Gap.md) now applies.

## General gap and dimension results

These statements have no genus bound. For a fixed closed point p let G(p) be the set of nonnegative orders for which no nonzero function has exactly that pole order at p and is regular everywhere else. Order zero is realized by 1.

- [Unbounded017](Unbounded017.lean) and [ExistPole017](ExistPole017.lean) prove the existence of some positive sole pole order at each p. Assuming only constants are regular away from p lets one omit p in the dimension estimate. The independent family from the [degree proof](Degree.md), applied to an inverse parameter, contradicts this improved estimate.
- [Cofinite017](Cofinite017.lean) starts with an available order m and produces an order mk+1 by clearing other poles. Products realize all sufficiently large orders. Thus G(p) is finite.
- [GapBasis017](GapBasis017.lean) proves that inverse parameter powers indexed by G(p) give a basis of the one-point obstruction space. A nontrivial relation would realize the largest gap appearing with nonzero coefficient. Cancelling leading terms proves spanning. Consequently gapRank p equals the cardinality of G(p).
- [Dimension017](Dimension017.lean) gives a basis for L(np) indexed by realized orders from 0 through n. For every n it proves

      dim L(np) + # {i in G(p) with i ≤ n} = n + 1.

  For sufficiently large n, the count is the total number of gaps. This calculation uses the gap count and does not identify that count with the genus defined by global forms.

Finally dim L(2p) ≥ 2 is equivalent to existence of a sole double pole. A simple pole also suffices by squaring. Under the genus bound, gapRank p ≤ 1 is equivalent to this same condition at p. See [DoubleAudit.txt](DoubleAudit.txt) for the precise signatures and axiom checks.
