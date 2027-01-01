# Experiment 017 · Pole orders and regular derivatives

## What the new result says

Let C be a proper smooth integral curve of relative dimension one over ℂ. Suppose two rational functions have no poles away from the same closed point p, and have pole orders exactly two and three there. Then C carries a nonzero regular derivation. In the axis problem with at least eight distinct real anchors and the original presentation assumptions, q = 0.

The Lean theorems [vector_of_two_three and axis_two_three](GapAxis017.lean) require neither an equation for C nor a separate field generation hypothesis on these two functions. The original assumption that the distance coordinates present the curve is still used by the axis argument. The exceptional case of a simple pole is covered by the previous construction.

A second theorem, vector_small_gap, uses only a bound on the dimension of an obstruction space at one point. The implication from the project's genus is GapGoal below, proved later in [Trace017](Trace017.lean).

## A local test for regularity

[Chart017](Chart017.lean) obtains an affine neighbourhood whose differential module is free of rank one. A regular germ is a quotient with invertible denominator in the stalk. The quotient rule therefore gives a common lower bound for the orders of derivatives of all regular germs at the chosen point, for any rational derivation D. See [BoundD017](BoundD017.lean).

Let v denote the order there. If f is nonzero with v(f) = m > 0, the test is

    D preserves the stalk  ↔  Df = 0 or v(Df) ≥ m − 1.

The forward implication was available from the order estimates. For the converse write f = tᵐu with t a parameter and u a unit. If all regular derivatives have order at least k < 0, differentiating this identity improves the bound for Dt to k + 1. For any regular g write g = c + th using the residue c. This improves the bound for Dg as well. Iteration proves regularity. See [Raise017](Raise017.lean) and [TestD017](TestD017.lean).

## Constructing a vector field on a cubic

Write K = ℂ(x,y), with y² = x³ + ax + b. [PlaneChart017](PlaneChart017.lean) and [Uniform017](Uniform017.lean) prove a local parameter criterion. If a common unit Q times each coordinate difference is divisible by t in the coordinate ring, this property extends to every polynomial. Induction on positive order shows v(t) divides every nonzero polynomial's order. The field generation assumption then gives v(t) = 1 by applying divisibility to a parameter written as a quotient. This handles higher-degree projections.

[Value017](Value017.lean) tracks residues. At a finite point (c,d), use x−c when d is nonzero. At d = 0 use y and the nonzero derivative of the cubic at c. At infinity set u = x/y and v = 1/y. The equation becomes

    v (1 − a u v − b v²) = u³.

The parenthesized factor has residue one, so u is a parameter. Both charts are proved in [FiniteCubic017](FiniteCubic017.lean) and [Infinity017](Infinity017.lean).

[CubicD017](CubicD017.lean) scales a nonzero derivation to obtain Dx = 2ey and Dy = e(3x²+a) for a scalar e. The derivative of u is e(2auv + 3bv² − 1), regular at infinity. [Models017](Models017.lean) supplies the single-generator case and the two applications axis_cubic and graph_cubic. The graph result excludes constant projections only.

For a repeated root c the cubic factors as (x−c)²(x+2c). The ratio y/(x−c) generates K unless x = c, in which case y suffices. [Singular017](Singular017.lean) works on the given smooth model even when its plane equation is singular. [Short017](Short017.lean) completes the square and shifts the x coordinate, also proving that the transformed pair still generates K.

## From pole orders to the equation

Assume there is no function with a unique pole of order one. Let x and y have sole poles of orders two and three at p. The monomials xⁱ and xⁱy provide every order at least two. Subtraction of a suitable scalar multiple cancels each leading pole coefficient. The remainder at order at most one must be constant by the assumption and properness.

[PoleGen017](PoleGen017.lean) first applies this to all functions regular away from p. For any other function, multiplying by powers of x−c at its remaining poles clears those poles without introducing new ones away from p. Dividing back proves K = ℂ(x,y). [Equation017](Equation017.lean) reduces y² successively using x³, xy, x², y and x. The leading coefficient is nonzero. The helpers are in [Sole017](Sole017.lean).

## The obstruction space at one point

For a fixed p, take a rational function u as a representative of a local principal part at p, with zero principal part at every other point. Map it to its class modulo families differing from one global rational function by regular germs. The dimension of the image is gapRank p. This counts obstructions at p only. It does not use the dimension of the unrestricted product quotient.

[Gap017](Gap017.lean) proves that if this rank is at most one and there is no simple pole, a local simple pole u gives a nonzero class spanning the image. For every n ≥ 2 the class of uⁿ is a scalar multiple of that of u. Subtracting this multiple leaves a solvable principal part of exact order n. Taking n = 2 and n = 3 now gives the vector field.

**Later result.** [Trace017](Trace017.lean) proves DoublePoleGoal in `double_complete`. Applying `double_goal_iff_gap.mp` gives GapGoal, as used in `vector_complete`. This argument does not identify gapRank with the genus by definition.

## A separate dual approach

[PrincipalParts017](PrincipalParts017.lean), [Balance017](Balance017.lean) and [LocalTest017](LocalTest017.lean) prove a finite interpolation criterion by linear separation. The tests are families of linear functionals vanishing on regular germs and summing to zero on each global function. [NoObstruction017](NoObstruction017.lean) proves all tests vanish exactly when a simple pole exists somewhere.

[Detect017](Detect017.lean), [RationalForm017](RationalForm017.lean) and [Duality017](Duality017.lean) give a second conditional reduction. Representing every such family by a global differential with local residue functionals would suffice. This representation was not proved in general. The pole-order route, which the final proof uses, does not assume it.

See [GapAudit.txt](GapAudit.txt) for exact statements and axioms. The axis theorem from genus alone and the classification of moving graph pairs do not follow from this supplement alone. They are proved in [Trace017](Trace017.lean) and [Complete017](Complete017.lean).
