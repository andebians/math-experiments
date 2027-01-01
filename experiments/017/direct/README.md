# 017 · A differential approach on the covering curve

Can one handle higher-degree projections without constructing the dual curve in the proof of Experiment 008, Proposition Vojta–Pasten (label prop:line)? This standalone supplement takes the function field of the curve carrying the distances as its starting point. It includes the original 017 definitions. No priority claim is made.

## Necessary conditions for PartA

[Match017](Match017.lean) proves forward_constraints. The two projections satisfy a nonzero polynomial relation of degree at most two in each variable. Their pole degrees on the covering curve differ by at most a factor of 3/2. This leaves the genuinely quadratic case open. See the [counting argument](Match.md) and [audit](MatchAudit.txt).

## PartA proved from adapted geometry to the genus bound

[Circle017](Circle017.lean) proves partA_reverse for the original presentation, lift and adapted geometry. A lift on an adapted line or circle has genus at most one. This implication also holds for collinear anchors. The count and injectivity are used only for the circle.

The theorem classification_iff_forward reduces Geometry017.Classification to exactly ForwardA. The open direction is to deduce the existence of an adapted line or circle containing the lift from the genus bound for noncollinear anchors. See the [proof outline](Circle.md), [type check](CircleAudit.lean) and [axiom report](CircleAudit.txt).

## PartB proved in both directions

[Converse017](Converse017.lean) proves partB_complete with the original type Geometry017.PartB. The [audit](ConverseAudit.lean) checks the exact type and records [axiom dependencies](ConverseAudit.txt). Under the presentation and lift hypotheses for eight or more distinct real anchors, genus at most one is equivalent to the signed form. In fact the genus in this case is zero.

For the reverse implication, the signed form expresses every distance as ±(x−aᵢ). The presentation therefore gives K = ℂ(x), with x nonconstant. At each closed point, x−c for the local value c, or 1/x at a pole, has order one. Indeed its positive order divides the order of every nonzero rational function, including a local parameter. Write a global differential generically as a dx. Regularity makes a regular everywhere and forces it to vanish at each pole of x. Properness makes a constant, so it vanishes. Injectivity at the generic point gives genus zero. This direction needs neither the anchor count nor the initial lift.

The equivalence above concerns the axis case only.

## Axis bound proved

[Trace017](Trace017.lean) proves axis_complete and the forward direction of PartB. The key result double_everywhere constructs a sole double pole at every closed point under the genus bound. For the graph case both projections are nonconstant. See the [proof](Trace.md) and [Lean audit](TraceAudit.txt).

The sections below describe earlier milestones. The previous open double-pole, gap and vector-field hypotheses are now discharged.

## Earlier double-pole reduction

[GapDouble017](GapDouble017.lean) proves the axis conclusion for genus at most one given a single function with a unique double pole. The triple pole is now derived. [DoubleBound017](DoubleBound017.lean) proves equivalence of GapGoal with existence of a point satisfying dim L(2p) ≥ 2 on each curve of genus at most one. This existence statement is open. The general gap-basis theorem and one-point dimension formula are independent of the genus assumption. See the [proof and remaining issue](Double.md) and [Lean audit](DoubleAudit.txt).

## Previous pole-order result

[GapAxis017](GapAxis017.lean) proves the axis result if two functions have sole poles of orders two and three at a common point. [Models017](Models017.lean) treats a given smooth Weierstrass presentation, including the case of projections of higher degree. The remaining genus implication is explicit in GapGoal. See the [proof outline](Gap.md) and [Lean audit](GapAudit.txt).

## Earlier vector field reductions

[Vector017](Vector017.lean) proves the axis conclusion on a curve with a function having just one simple pole. [One017](One017.lean) gives the vector field from a locally generating global differential. [Alternative017](Alternative017.lean) combines both constructions under one explicit remaining hypothesis, AlternativeGoal. The full genus bound remains open. See the [proof and open step](Vector.md) and [audit](VectorAudit.txt).

## Degree formula

[Degree017](Degree017.lean) proves that every nonzero rational function on a smooth proper integral complex curve has principal divisor of degree zero. There is no genus hypothesis. [AxisDegree017](AxisDegree017.lean) constructs the divisor data and derives both FibreInput and PlaneInput once a nonzero regular vector field is supplied. See the [proof outline](Degree.md) and [Lean audit](DegreeAudit.txt).

## What Lean checks

See [General.lean](General.lean) and [Audit.txt](Audit.txt). In a characteristic-zero field K over ℂ with a nonzero ℂ-derivation D, take at least eight distinct constant anchors. The distances rᵢ generate K over ℂ. No projection is required to generate K.

* axis_general proves v = 0 from rᵢ² = (x − aᵢ)² + v **assuming FibreInput and PlaneInput**.
* graph_general proves Dz and Dw are both nonzero from rᵢ² = (z − aᵢ)(w − bᵢ), with the bᵢ also distinct constants, **assuming FibreInput**. It does not classify nonconstant pairs. Take bᵢ to be the complex conjugates of the aᵢ for 008.

The geometric inputs are explicit hypotheses. The audit lists logical axioms and does not discharge these hypotheses. Neither original target is closed.

## Argument

[Differential](Differential.lean) and [Contact](Contact.lean) use brackets [f,g] = (Df)g − f(Dg) and Δ = (Dv)² + 4v(Dx)². For Aᵢ = (x − aᵢ)² + v the two identities are

    (aᵢ − aⱼ) Δ = (aᵢ − aⱼ) DAᵢ DAⱼ − 2[Aᵢ,Aⱼ] Dx
    Δ = (DAᵢ)² − 4[Aᵢ,x − aᵢ] Dx.

Local scaling by t multiplies a bracket by t². If the scaled sections have orders at least 2i and 2j, their scaled bracket has order at least i+j. [Count](Count.lean) sums the resulting bounds. Eight finite sections and the section at infinity contribute 9d/2 to the order of t⁴Δ, exceeding the budget 4d for a nonzero section. Thus Δ vanishes.

If Dx and v are nonzero, y = −Dv/(2Dx) satisfies y² = −v. Differentiating gives Dy = Dx, so c = x − y is constant for D and Aᵢ = (c − aᵢ)(2x − aᵢ − c). This also covers a vanishing Aᵢ by taking c = aᵢ directly. [Four](Four.lean) excludes four distinct finite even fibres plus infinity by applying the same count to the derivative. [Reduction](Reduction.lean) handles the loss of one anchor or two-to-one collisions when Dx vanishes. [DirectAxis](DirectAxis.lean) combines the cases. [General](General.lean) uses intermediate-field induction to deduce that some Drᵢ is nonzero.

## Curve-specific construction

[AxisOnCurve.lean](AxisOnCurve.lean) uses the original [model](Geometry017.lean) and [genus](Geometry017/Genus.lean) from Experiment 017 on GitHub. The result axis_of_geometry has the conclusion of AxisBound with one explicit extra hypothesis, GeometricInput. It is a conditional theorem. Its proof uses the same constants map, the actual function field, and the subfield closure from PresentsCurve.

[CurveBridge.lean](CurveBridge.lean) indexes orders by the closed points of that model. Regularity means membership in the image of the stalk in the generic stalk, via specialization. It proves that constants belong to the stalk, that a function killed by the vector field is constant, and that a moving function has a pole. [LocalOrder](LocalOrder.lean) proves the one-order derivative loss from preservation of the local ring. [Kernel017](Kernel017.lean) proves that a nonzero element of the kernel cannot have positive order. Factoring out a power of a local parameter and subtracting residues inductively forces all derivatives of regular functions to vanish to arbitrarily high order if such an element exists.

[Orders](Orders.lean) proves the degree budget from the principal divisor degree formula, checking regularity at every point. [Series](Series.lean) builds the normalized sections from a finite family of nonzero scaled squares containing 1. At each point divide by a member of least order. This gives nonnegative even orders with at least one unit. The normalization may vary from point to point. [BuildFibres](BuildFibres.lean) proves disjointness and constructs FibreInput, using 1 and y² in the empty case. [Incidence](Incidence.lean) and [BuildPlane](BuildPlane.lean) construct PlaneInput. Differences of two line equations recover the scaled x coordinate, and a third contact would force every normalized section to vanish. Neither construction requires a bound on projection degree.

### Principal divisors on the original model

[Geometric017.lean](Geometric017.lean) and [Dvr017.lean](Dvr017.lean) now construct the local orders and prove finite support. These proofs use Ring.ordFrac in the pinned Mathlib version. No dependency upgrade or imported proof from gln was needed.

* Given a discrete valuation ring, dvrOrder uses the integer logarithm of the multiplicative order, proves the product and triangle laws and obtains an element of order one. dvr_mem identifies nonnegative order with membership in the image of the ring.
* For a proper integral model, noeth_of_proper supplies Noetherianity and compactness. A closed point exists by compactness. The residue calculation identifies the scalar map at that point with the inverse of the residue field isomorphism over ℂ. actual_residue gives the required order-one congruence.
* Assuming all closed stalks are DVRs, actual_finite shows that the orders of each nonzero function are supported on a finite set. A function is a unit on some nonempty open. Every irreducible component of the complement contains at most one closed point since a closed point has coheight one. Noetherianity gives finitely many components. Zero is assigned the zero divisor by convention.
* actualPrincipal is a finitely supported integer function on closed points. divisorsOfDegree builds the previous Divisors structure from the DVR hypothesis and the degree formula. See [DivisorAudit.txt](DivisorAudit.txt) for signatures and axiom reports.

### From smoothness to local orders

[Smooth017.lean](Smooth017.lean) proves smooth_dvr. Standard smooth charts over the complex point give étale maps from a polynomial ring in one variable to the affine coordinate rings. Flatness gives injectivity. A field of finite type over the Jacobson base would be integral over it, which would make the polynomial ring a field. Thus the closed-point localization is not a field. Unramifiedness identifies its maximal ideal with the extension of a principal ideal on the affine line. The local Noetherian domain is therefore a DVR. The equivalence between its cotangent dimension and the DVR property gives smooth_cotangent.

The constructor principalOnCurve needs only the original model, integrality, properness and smoothness of relative dimension one. Individual stalk valuations, compatibility, residue calculations and finiteness of the support are no longer separate hypotheses. The genus bound plays no role in this construction.

### Poles and fibres

[Proper017.lean](Proper017.lean) proves constant_of_all_stalks by the valuative criterion of properness. Membership in every closed-point stalk implies membership at every point and then in every valuation subring containing the scalars. Their intersection is the integral closure of the scalars. Algebraic closedness gives constancy. Every nonconstant function has a pole and a zero by applying this result to the function and its inverse. See [ProperAudit.txt](ProperAudit.txt).

[Fibres017.lean](Fibres017.lean) proves that two nonzero functions with pointwise comparable principal divisors differ by a nonzero constant factor. For nonconstant f, all f−a have identical pole multiplicities, every finite fibre is nonempty and distinct fibres have disjoint supports. See [FibreAudit.txt](FibreAudit.txt).

### Remaining obligations

The sole additional hypothesis of axis_of_vector is VectorGoal. For every such curve of genus at most one, produce a nonzero complex derivation of the function field preserving all closed-point stalks. The earlier vector_reduction derives this from AlternativeGoal. The alternative is detailed in Vector.md. The independent route in Gap.md requires only the one-point rank bound.

[Finish017](Finish017.lean) derives the forward direction of PartB under VectorGoal. The converse is separate. For the graph equation, graph_from_vector proves that both derivatives are nonzero given a regular nonzero vector field and the presentation hypotheses. GraphGoal for two varying coordinates remains open. Earlier audits are retained to show the intermediate conditional reductions. The original model files come from andebians/math-experiments, experiments/017/lean. The extracted genus definition retains its attribution and [license](LICENSE-gln).

## Reproduction

Lean 4.33.1 with Mathlib pinned as in Experiment 008. Run from the extracted directory.

    lake update
    lake exe cache get
    lake build
    lake env lean General.lean
    lake env lean CurveAudit.lean
    lake env lean DivisorAudit.lean
    lake env lean SmoothAudit.lean
    lake env lean ProperAudit.lean
    lake env lean FibreAudit.lean
    lake env lean DegreeAudit.lean
    lake env lean VectorAudit.lean
    lake env lean GapAudit.lean
    lake env lean DoubleAudit.lean
    lake env lean TraceAudit.lean
    lake env lean ConverseAudit.lean
    lake env lean CircleAudit.lean
    lake env lean MatchAudit.lean

Local checks used the Lean compiler directly against the available Mathlib binary cache, in dependency order from lakefile.toml. The cache revision was not independently identified. The pinned Lake configuration was checked separately. No clean network rebuild was run.
