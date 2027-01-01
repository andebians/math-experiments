# Necessary conditions for the forward direction

Fix any eight distinct anchors. Put z = x + iy and w = x − iy. The degrees d and e below are the total pole orders of z and w on the smooth proper curve carrying the distance functions. Write D = max(d,e). All counting takes place on this curve. No identification with the normalization of the projected image is assumed.

## Nine marked pairs

Use the eight pairs (a, conjugate(a)) and the pair at infinity. At each closed point the contact of a coordinate with a finite mark is the positive part of the order of its difference from that mark. At infinity the contact equals the pole order. Each coordinate can meet at most one mark at each point.

For each marked pair the two contacts have even sum. Indeed, the square equation gives even parity after subtracting the two pole orders. An anchor missed by both coordinates shows the pole orders themselves have even sum. This includes points over infinity.

Count a shared hit once when both contacts for the same pair are positive. For each point and a nonzero regular vector field V, the local sum of z contacts is bounded by twice the order of V(z) plus four times the pole order of z plus the number of shared hits. A contact of order one forces a shared hit by parity. For larger orders the derivative accounts for at least the contact order minus one, using 1/z at a pole.

Each of the nine z fibres has total contact d. The divisor of V(z) has degree zero. Summing gives at least 9d − 4d = 5d shared hits. Interchanging the coordinates gives at least 5D in total.

## Interpolation

Discard a mark of minimum weight. The other eight have at least 40D/9 hits, strictly more than 2d + 2e. The nine coefficients of a polynomial of bidegree at most (2,2) satisfy only eight homogeneous linear conditions. At infinity the condition is that the coefficient of z²w² vanish. Pulling back any such polynomial gives at least one order of vanishing per shared hit after accounting for poles. The degree bound forces the pullback to be zero.

The three heaviest marks similarly account for at least 5D/3 hits. If this exceeds d + e, the same reasoning with four coefficients forces a bilinear relation. Such a relation between nonconstant projections makes each a fractional linear function of the other, hence d = e. In all cases 2D ≤ 3 min(d,e).

## Scope

The polynomial is nonzero as a formal polynomial. Its coefficients may depend on the eight anchors selected. This step neither rules out an irreducible relation of bidegree (2,2) nor establishes the adapted geometry required by ForwardA. Both follow later, in [Disc017](Disc017.lean) and [Complete017](Complete017.lean). See the [outline](Disc.md).
