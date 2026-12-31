# Degree zero via finite-dimensional spaces of rational functions

This outlines principal_degree in [Degree017](Degree017.lean). See [DegreeAudit.txt](DegreeAudit.txt). Let C be the proper smooth integral complex curve of the project. For a closed point P write v_P for the normalized discrete order. The local orders, finite support, residue field calculation and constancy of everywhere regular functions are now checked in Lean.

For a nonzero function f, put z = sum of its positive orders and d = sum of the absolute values of its negative orders. It suffices to prove z ≤ d, then apply the same argument to the inverse. If z is zero the inequality is immediate.

## 1. One coefficient at a time

For an effective divisor E let L(E) consist of zero and all rational functions g satisfying v_P(g) ≥ −E(P) for every P. Then dim L(E) ≤ 1 + deg E.

[Bound017](Bound017.lean) proves the bound by cancelling one leading coefficient at a time. At E = 0 use constant_of_all_stalks. For E(P) > 0, choose a uniformizer t at P. Taking the residue of t^E(P) g is a linear functional on L(E) with kernel L(E−P). The dimension can therefore grow by at most one at each step, even if the functional is zero.

## 2. Separating finitely many points

Let S be the zeros of f. For each P in S construct e_P with v_P(e_P) = 0 and v_Q(e_P) ≥ v_Q(f) at all other Q in S.

[Separate017](Separate017.lean) rules out inclusion of the stalk at Q in the stalk at P for distinct points. Such an inclusion gives two maps from the spectrum of the stalk at P to the curve agreeing at the generic point. Separatedness forces equality, contradicting the distinct centres. Thus one can choose u regular at Q with a pole at P. Replacing u by u minus its residue at Q gives positive order at Q and negative order at P.

In [Jets017](Jets017.lean) the function u/(u−c) for a suitable nonzero scalar c is a unit at P, vanishes at Q and is regular throughout S. Avoid the finitely many c that cancel a nonzero residue at a point where u is a unit. Multiply suitably high powers of these functions over Q ≠ P to obtain e_P. The same denominator trick replaces a local parameter t by t/(t−c) of order one at P and regular everywhere in S. Denote the result by t_P.

## 3. Counting independent functions

The z functions b_(P,j) = e_P t_P^j, with P in S and 0 ≤ j < v_P(f), are regular throughout S. In any nonzero scalar combination, choose a point P with a nonzero coefficient and the smallest j there with nonzero coefficient. This summand has strictly smaller order at P than every other nonzero summand. The combination has order j at P.

[Independent017](Independent017.lean) proves the following. For every positive integer N the Nz functions f^k b_(P,j), with 0 ≤ k < N, are linearly independent. In any proposed relation take the smallest k with a nonzero coefficient, cancel f^k and use the preceding observation. The higher powers all have order at least v_P(f) at the chosen P.

In [Heights017](Heights017.lean) let B be a fixed effective divisor bounding all poles of the finite family b_(P,j), and let F be the pole divisor of f. The Nz functions lie in L(B+NF). Hence

    N z ≤ 1 + deg B + N d.

Choosing N > 1 + deg B rules out z ≥ d+1. This proves the desired inequality and therefore the degree formula after inversion. The estimate uses no genus hypothesis or Riemann–Roch.
