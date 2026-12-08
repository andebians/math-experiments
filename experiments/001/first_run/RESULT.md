# The maximum Manhattan length of a Hamiltonian path in a d-dimensional grid

*Research note, 2026-12-07. Not published or submitted anywhere.*

## Abstract

For the box D = [n₁] × … × [n_r] (all nᵢ ≥ 2) with the Manhattan metric, let M(D) be the largest
possible value of d(v₁,v₂) + d(v₂,v₃) + … + d(v_{N−1},v_N) over all orderings v₁,…,v_N of the N = ∏nᵢ
points of D (the *disorder number* of the grid graph P_{n₁} □ … □ P_{n_r}). Put
S(D) = Σᵢ (N/nᵢ)·⌊nᵢ²/2⌋ and let k be the number of even sides. We prove

- M(D) = S(D) − 1 if k = 0,
- M(D) = S(D) − k − 2^{k−1} + 1 if k ≥ 1,

with the single exceptional family D = 2 × n or n × 2, n ≥ 3 odd, where M(D) = S(D) − 2.

This answers Open Problem 1 of J. Yuan (arXiv:2611.19908, Nov 2026), who settled r = 2 and asked for the
value in dimension r ≥ 3, where "the smallest unresolved case is 2×3×4": M(2×3×4) = 101. It contains as
special cases the known formulas for paths, hypercubes and rectangles. The proof also gives an exact
description of all optimal orderings (Yuan's Problem 2).

Verification status: the upper bound M(D) ≤ S(D) − c(D) for every box outside the exceptional family,
and the complete statement M(2×3×4) = 101, are formalised in Lean 4 (Mathlib, no `sorry`, standard
axioms only); for 2 × odd Lean gives S − 1 and the sharp bound S − 2 is proved on paper. The matching
constructions are proved below on paper and were checked by an independent program on more than 43,000
distinct boxes (50,035 runs); the formula agrees with an exact dynamic programme on all 59 boxes with at
most 27 points. A separate referee pass re-implemented the constructions from the text alone and compared
the description of the optimal orderings with exhaustive counts on 37 small boxes.

## 1. The question

Yuan, *The maximum length of a Hamiltonian path in the grid graph P_m × P_n*, arXiv:2611.19908
(15 Nov 2026), determines M for rectangles. For a box with sides d₁,…,d_r and μᵢ = N/dᵢ the paper's
coordinate-by-coordinate argument gives the upper bound (its formula (6))

    U_r(D) = Σᵢ [ μᵢ⌊dᵢ²/2⌋ − 1[dᵢ even] − 1[μᵢ = 1 and dᵢ odd] ],

and it defines the gap κ_r(D) = U_r(D) − M(D). Its Section 6.3 lists three open problems; in paraphrase:

1. determine κ_r(D) for r ≥ 3 — the paper calls 2×3×4 (N = 24) "the smallest unresolved case";
2. give a direct combinatorial characterisation of the extremal orderings;
3. find an argument that is not one-dimensional, since the bound U_r is not sharp for r ≥ 3.

Its Section 6.1 tabulates six three-dimensional values (N ≤ 20), notes that they fit κ₃ = 2^{k−1} − 1 with
k the number of even sides, and says that the author could neither prove nor refute that pattern. The
paper acknowledges the use of a large language model for drafting and computational checks.

Previously known: r = 1, M = ⌊n²/2⌋ − 1 (Bulteau, Giraudo, Vialette 2021); all nᵢ = 2,
M = (2^{r−1} − 1)(2r − 1) + r (Dominus 2013, OEIS A271771); r = 2 up to an additive error 1 (Fried 2023)
and exactly (Yuan 2026); n × n was conjectured by McNeil (OEIS A179094).

## 2. Statement

**Theorem.** Let r ≥ 1, nᵢ ≥ 2, D = [n₁] × … × [n_r], N = ∏nᵢ, k = #{i : nᵢ even},
S(D) = Σᵢ (N/nᵢ)·⌊nᵢ²/2⌋. Then M(D) = S(D) − c(D), where

    c(D) = 1                     if k = 0,
    c(D) = k + 2^{k−1} − 1       if k ≥ 1 and D is not 2 × odd,
    c(D) = 2                     if D = [2] × [n] or [n] × [2] with n ≥ 3 odd   ("2 × odd").

**Corollaries.**

1. In Yuan's notation, for r ≥ 3: κ_r(D) = 2^{k−1} − 1 if k ≥ 1 and κ_r(D) = 1 if k = 0. (For r ≥ 2 and
   sides ≥ 2 one has U_r(D) = S(D) − k.)
2. Cubes n × n × n: M = 3n⁴/2 − 6 for n even and M = 3n²(n² − 1)/2 − 1 for n odd:
   18, 107, 378, 899, 1938, 3527, 6138, 9719, 14994 for n = 2,…,10.
   In general M([n]^r) = r·n^{r−1}·⌊n²/2⌋ − 1 (n odd) and r·n^{r+1}/2 − r − 2^{r−1} + 1 (n even).
3. Special cases: r = 1 gives ⌊n²/2⌋ − 1; nᵢ = 2 gives r·2^r − r − 2^{r−1} + 1 = (2^{r−1} − 1)(2r − 1) + r;
   n × n gives n³ − 3 (n even) and n³ − n − 1 (n odd), McNeil's conjecture.
4. (Extremal orderings, §7.) For k ≥ 1, D not 2 × odd, an ordering is optimal iff it starts and ends at
   central vertices, visits each of the 2^{k−1} antipodal pairs of orthants in one contiguous block, makes
   only loss-free steps inside a block, and each step between blocks loses exactly 1. §7 also treats
   k = 0 and 2 × odd.

A side of length 1 changes nothing and can be deleted, so nᵢ ≥ 2 is no restriction (only N ≥ 2 is needed).

## 3. The central idea

Measure every step against the centre of the box. For real numbers a, b

    |a − b| = |a| + |b|                        if a and b are not strictly on the same side of 0,
    |a − b| = |a| + |b| − 2·min(|a|,|b|)       if they are.

So a step u → v has length at most (distance of u to the centre) + (distance of v to the centre), with
equality exactly when u and v lie on opposite sides of the centre *in every coordinate* (a coordinate
sitting exactly at the centre is harmless). Summing along the path, the length is S(D) minus the centre
distances of the two endpoints minus the losses.

On an even side no point sits at the centre, so a loss-free step must reverse the sign of every even
coordinate: it leads from an orthant to the antipodal orthant. The loss-free graph therefore falls into
2^{k−1} pieces, one for each antipodal pair of orthants, and a Hamiltonian path has to pay at least one
unit each of the 2^{k−1} − 1 times it changes piece. The endpoints pay their distance to the centre, at
least k/2 each. That is the whole upper bound; the one-coordinate-at-a-time bound sees the term k but not
the term 2^{k−1} − 1, which is a connectivity obstruction that only exists in the product.

Odd sides create no further obstruction, because the points of their middle layer are compatible with
everything and act as free connectors. Two boundary effects remain. If there is no even side at all, the
two endpoints cannot both be the centre, which costs 1. And in 2 × odd the middle layer has only two
points: they would have to serve both as the two endpoints and as the connector between the low and the
high half, which is one point too few, so the cost is 2 instead of 1.

## 4. Notation and the cost identity

For v ∈ D put xᵢ(v) = vᵢ − (nᵢ+1)/2, wᵢ(v) = |xᵢ(v)|, w(v) = Σᵢ wᵢ(v), sᵢ(v) = sgn xᵢ(v), and
hᵢ = ⌊nᵢ/2⌋. On an even side xᵢ ∈ {±1/2, ±3/2, …, ±(hᵢ − 1/2)}, on an odd side xᵢ ∈ {−hᵢ,…,hᵢ}.
Let E, O be the sets of even and odd sides, k = |E|, q = |O|.

A coordinate i is a *clash* of (u,v) if sᵢ(u)·sᵢ(v) = 1. Put

    λ(u,v) = 2 · Σ_{i clash of (u,v)} min(wᵢ(u), wᵢ(v)).

**Lemma 4.1.** d(u,v) = w(u) + w(v) − λ(u,v). A clash on an even side contributes an odd integer ≥ 1 to
λ, a clash on an odd side an even integer ≥ 2. Hence λ(u,v) is a non-negative integer, λ(u,v) = 0 iff
there is no clash (u, v are *compatible*), and λ(u,v) = 1 iff there is exactly one clash, it is on an even
side i, and min(wᵢ(u), wᵢ(v)) = 1/2.

*Proof.* Apply the displayed identity of §3 in each coordinate. ∎

**Lemma 4.2.** For an ordering π = (v₁,…,v_N),

    length(π) = S(D) − cost(π),    cost(π) = w(v₁) + w(v_N) + Σ_{t<N} λ(v_t, v_{t+1}).

*Proof.* Sum Lemma 4.1 over the steps; every interior vertex is counted twice, so
length = 2Σ_v w(v) − w(v₁) − w(v_N) − Σλ. Finally Σ_{x=1}^{n} |x − (n+1)/2| = ⌊n²/4⌋ and
2⌊n²/4⌋ = ⌊n²/2⌋, hence 2Σ_v w(v) = Σᵢ (N/nᵢ)⌊nᵢ²/2⌋ = S(D). ∎

So M(D) = S(D) − c(D) with c(D) the minimum cost, and the Theorem is the statement about c(D).
Note w(v) ∈ k/2 + ℤ, so cost(π) is always an integer.

## 5. Lower bound for the cost (upper bound for M)

**Proposition 5.1.** (a) If k = 0 then cost(π) ≥ 1. (b) If k ≥ 1 then cost(π) ≥ k + 2^{k−1} − 1.
(c) If D = [2] × [n], n ≥ 3 odd, then cost(π) ≥ 2 (and likewise for [n] × [2], by swapping coordinates).

*Proof.* (a) All w(v) are integers and only the centre has w = 0; v₁ ≠ v_N.

(b) Every vertex has wᵢ ≥ 1/2 on each even side, so w(v₁) + w(v_N) ≥ k. Let σ(v) ∈ {±1}^E be the sign
vector of v on the even sides and call {σ, −σ} the *class* of v; there are 2^{k−1} classes and each
contains a vertex. If σ(v) ≠ −σ(u) then some even side is a clash and λ(u,v) ≥ 1. In particular every
step between two different classes costs at least 1, and a sequence that meets all 2^{k−1} classes
contains at least 2^{k−1} − 1 such steps.

(c) Here k = 1 and (b) gives cost ≥ 1; suppose cost = 1. Then w(v₁) = w(v_N) = 1/2, so the endpoints are
the two vertices (1,m), (2,m) with m = (n+1)/2, and all steps are loss-free. A loss-free step changes the
first coordinate, so the first coordinate alternates along π. The interior vertices all have second
coordinate ≠ m, and consecutive ones cannot be on the same side of m, so their sides alternate as well.
Hence all vertices with second coordinate < m have the same first coordinate — but (1,1) and (2,1) both
occur. Contradiction; cost is an integer, so cost ≥ 2. ∎

## 6. Constructions (lower bound for M)

For a vertex v let σ(v) ∈ {±1}^E and τ(v) ∈ {−1,0,1}^O be its sign vectors on the even and on the odd
sides. For α, β ∈ {−1,0,1}^q write α ⊥ β if αᵢβᵢ ≠ 1 for all i, and α ≈ β (*weak agreement*) if
αᵢβᵢ ≠ −1 for all i. Then

    u, v compatible  ⟺  σ(u) = −σ(v) and τ(u) ⊥ τ(v);          α ⊥ β ⟺ (−α) ≈ β;        α ⊥ −α.

The number of vertices with given (σ,τ) is a·μ(τ), where a = ∏_{i∈E} hᵢ and μ(τ) = ∏_{i∈O, τᵢ≠0} hᵢ; it
does not change under σ ↦ −σ or τ ↦ −τ. Compatibility depends only on (σ,τ), so vertices with the same
sign vectors are interchangeable.

**Lemma 6.1 (sign sequences).**
(i) For q ≥ 1 there is a sequence ρ¹,…,ρ^P, P = (3^q − 1)/2, containing exactly one vector of each
antipodal pair {ρ,−ρ} of non-zero vectors of {−1,0,1}^q, with ρ^j ≈ ρ^{j+1} for all j and ρ^P a signed
unit vector.
(ii) For q ≥ 2 there is an ordering η¹,…,η^{3^q−1} of all non-zero vectors of {−1,0,1}^q with
η^j ≈ η^{j+1} for all j.

*Proof.* For c = ±1 let G_m(c) be the reflected ternary Gray sequence of {−1,0,1}^m for the digit order
(−c, 0, c): G₀ = (∅) and G_m(c) = (−c)·G_{m−1}(c), 0·G_{m−1}(c) reversed, c·G_{m−1}(c). It starts at
(−c,…,−c), ends at (c,…,c), and consecutive terms differ in one coordinate by one digit step, so they
weakly agree.

(i) Let ε₀ = c₀ = 1, ε_{j+1} = c_j, c_{j+1} = −c_j, and for j = 0,…,q−1 let block B_j consist of the
vectors (0^j, ε_j, ρ), ρ running through G_{q−j−1}(c_j). B_j contains one vector of every antipodal pair
whose first non-zero entry is in position j+1. Consecutive terms inside a block weakly agree. The last
term of B_j is (0^j, ε_j, c_j,…,c_j) and the first term of B_{j+1} is
(0^{j+1}, ε_{j+1}, −c_{j+1},…,−c_{j+1}) = (0^{j+1}, c_j, c_j,…,c_j); they weakly agree. The last block
is the single unit vector (0^{q−1}, ε_{q−1}).

(ii) For q = 2 take (1,−1),(1,0),(1,1),(0,1),(−1,1),(−1,0),(−1,−1),(0,−1). If H is such an ordering for
q−1, then (H,1), (0,…,0,1), (H,0), (0,…,0,−1), (H,−1) is one for q, where (H,x) is H with x appended
to every term: neighbours inside (H,x) weakly agree because they do in H, and (0,…,0,±1) weakly agrees
with every vector whose last entry is not ∓1. ∎

### Case k = 0: all sides odd

**Proposition 6.2.** If k = 0 there is an ordering of cost 1.

*Proof.* Let z be the centre and ρ¹,…,ρ^P as in Lemma 6.1(i). Take z first; then, for j = 1,…,P, the
μ(ρ^j) vertices of type ρ^j and the μ(ρ^j) vertices of type −ρ^j alternately, beginning with type ρ^j;
choose the very last vertex (its type −ρ^P is a signed unit vector) to be the neighbour of z of that
type. This lists 1 + Σ_j 2μ(ρ^j) = N vertices. All steps are loss-free: z is compatible with everything,
ρ^j ⊥ −ρ^j, and the step from type −ρ^j to type ρ^{j+1} is compatible because ρ^j ≈ ρ^{j+1}. The cost is
w(z) + w(last) = 0 + 1. ∎

Example 3 × 3: 22, 31, 13, 32, 12, 33, 11, 23, 21 has length 23 = 24 − 1.

### Case k ≥ 1: at least one even side

Fix a class {e, −e}; let A, B be the sets of vertices with σ = e and σ = −e, and A_ρ, B_ρ those with
τ = ρ. So |A_ρ| = |B_ρ| = |A_{−ρ}| = a·μ(ρ); u ∈ A_ρ and v ∈ B_ρ' are compatible iff ρ ⊥ ρ'; two vertices
on the same side are never compatible. The *central vertex* of A has xᵢ = eᵢ/2 on the even sides and
xᵢ = 0 on the odd sides; its weight is k/2, and it lies in A₀.

*Tokens.* A **Z-token** is a single vertex of A₀ ∪ B₀. For ρ ≠ 0 the **U_ρ-token** consists of the
2a·μ(ρ) vertices of A_ρ ∪ B_{−ρ}, listed alternately from the two sets (they are compatible as ρ ⊥ −ρ),
beginning on whichever side is prescribed.

**Lemma 6.3 (concatenation).** Let T₁,…,T_s be a sequence of tokens which contains every U_ρ (ρ ≠ 0)
exactly once and exactly 2a Z-tokens, and such that ρ ≈ ρ' whenever two U-tokens U_ρ, U_ρ' are adjacent in
the sequence (U-tokens separated by a Z-token are not restricted).
Start in A and let every token begin on the side opposite to the last vertex before it. The result is an
ordering of A ∪ B in which all steps are loss-free.

*Proof.* Sides alternate by construction. A U-token has even length, so the j-th Z-token lies in A for j
odd and in B for j even; thus a vertices of A₀ and a of B₀ are needed, which is what is available. The
U-tokens exhaust A_ρ and B_{−ρ} for all ρ ≠ 0, i.e. everything else. Junctions: a Z-vertex has τ = 0 and
is compatible with every vertex of the other side. If U_ρ ends in B, its last vertex is in B_{−ρ} and
U_ρ' begins in A_ρ'; they are compatible iff −ρ ⊥ ρ', i.e. ρ ≈ ρ'. If U_ρ ends in A, its last vertex is
in A_ρ and U_ρ' begins in B_{−ρ'}; compatible iff ρ ⊥ −ρ', i.e. ρ ≈ ρ'. ∎

**Lemma 6.4.** If q = 0, or q ≥ 2, or a ≥ 2, every class has a loss-free ordering that starts at the
central vertex of A and ends at the central vertex of B.

*Proof.* Use Lemma 6.3 with the token sequences

    q = 0:          Z^{2a}
    q ≥ 2:          Z, U_{η¹}, U_{η²}, …, U_{η^{3^q−1}}, Z^{2a−1}        (η as in Lemma 6.1(ii))
    q = 1, a ≥ 2:   Z, U₊, Z, U₋, Z^{2a−2}

The first token is a Z-token in A and the last one is the 2a-th Z-token, in B; let them be the central
vertices. ∎

**Proposition 6.5.** If k ≥ 1 and D is not 2 × odd, there is an ordering of cost k + 2^{k−1} − 1. If
D = 2 × odd there is one of cost 2.

*Proof.* Let e¹,…,e^C (C = 2^{k−1}) be the orthants whose first even coordinate is +, ordered by a
binary Gray code on the remaining k−1 coordinates; they represent every class once and consecutive ones
differ in exactly one coordinate. Class j is traversed from side A = e^j to side B = −e^j.

*Generic case (q = 0 or q ≥ 2 or a ≥ 2).* Concatenate the orderings of Lemma 6.4 for j = 1,…,C. The step
between class j and class j+1 goes from the central vertex of −e^j to the central vertex of e^{j+1}:
there is no clash on odd sides (both are at the centre there), and the clashes on even sides are the
coordinates where −e^j and e^{j+1} agree — exactly one, with both weights equal to 1/2. So this step
costs 1 (Lemma 4.1), all other steps cost 0, and the endpoints are central vertices:
cost = k/2 + k/2 + (C − 1).

*Remaining case q = 1, a = 1* (all even sides equal 2, one odd side 2h+1). Each side of a class now has
one vertex of type 0 (its central vertex), h of type + and h of type −.

If k = 1 (D = 2 × odd) use Z, U₊, Z, U₋: it starts at the central vertex of A and ends in B₊; let the
last vertex be the one next to the middle layer. Cost = 1/2 + 3/2 = 2.

If k ≥ 2 use, with Lemma 6.3 inside each class,

    class 1:            Z, U₊, Z, U₋                (starts at the central vertex of A, ends in B₊)
    class j, 1<j<C:     U₋, Z, Z, U₊                if class j−1 ended in B₊   (starts in A₋, ends in B₋)
                        U₊, Z, Z, U₋                if class j−1 ended in B₋   (starts in A₊, ends in B₊)
    class C:            U₋, Z, U₊, Z                if class C−1 ended in B₊
                        U₊, Z, U₋, Z                if class C−1 ended in B₋   (ends at the central vertex of B)

In every line the two U-tokens are separated by a Z-token, the first Z-token falls in A and the second
in B, so each class is traversed loss-free. A step between classes goes from a vertex with signs
(−e^j, ±) to one with signs (e^{j+1}, ∓): no clash on the odd side, exactly one clash on the even sides,
and all even weights are 1/2, so the step costs exactly 1. The first and the last vertex are central.
cost = k/2 + k/2 + (C − 1). ∎

Propositions 5.1, 6.2 and 6.5 prove the Theorem. ∎

Example 2 × 3 × 4 (k = 2, S = 104, M = 101), produced by `construct.py`:
223 111 234 112 233 121 214 131 213 132 224 122 | 222 114 231 113 232 124 211 134 212 133 221 123.
The bar marks the only lossy step, 122 → 222: the two vertices are on opposite sides in the first
coordinate, at the centre in the second, and clash in the third (both on the low side, next to the
centre), so the step loses exactly 1. The endpoints 223 and 123 are central vertices (weight 1 each):
cost = 1 + 1 + 1 = 3 and length = 104 − 3 = 101.

## 7. Extremal orderings

Reading the proof of Proposition 5.1 for equality gives all optimal orderings.

**k ≥ 1, D not 2 × odd.** cost(π) = k + 2^{k−1} − 1 holds iff

1. v₁ and v_N are central vertices (next to the centre on every even side, at the centre on every odd
   side);
2. π changes class exactly 2^{k−1} − 1 times, i.e. every antipodal pair of orthants is visited in one
   contiguous block;
3. every step inside a block is loss-free: its two vertices lie in opposite orthants and are not strictly
   on the same side of the centre in any odd coordinate;
4. every step u → v between blocks has λ(u,v) = 1: exactly one clash, on an even side i, with
   min(wᵢ(u), wᵢ(v)) = 1/2 — in that one coordinate, at least one of u, v is next to the centre. (Neither
   vertex has to be a central vertex: in 2 × 4 the optimal ordering 23, 12, 24, 11, 14, 21, 13, 22 makes
   its lossy step 11 → 14 between two corners.)

**k = 0.** π is optimal iff its endpoints are the centre and a neighbour of the centre and all steps are
loss-free.

**2 × odd.** π is optimal iff all steps are loss-free and the endpoints are a middle-layer vertex and a
vertex next to the middle layer. Indeed cost(π) = 2 means that (w(v₁) + w(v_N), Σλ) is (2, 0) or (1, 1).
In the second case the endpoints are the two middle-layer vertices, which differ in the coordinate of
length 2, and exactly one step fails to change that coordinate; but then it changes 2n − 2 times, an even
number, and the endpoints would agree in it. In the first case the two endpoint weights are 1/2 and 3/2.

These descriptions were compared with the true sets of optimal orderings, by full enumeration or by a
counting subset DP written independently of the code above (`experiments/review/brute.py`), on 37 boxes
with N ≤ 20, among them 2×4 (28 optimal orderings), 3×3 (464), 2×2×2 (48), 2×2×3 (16), 4×4 (124,416),
2×9 (663,552) and 4×5 (21,233,664): the sets coincide in every case.

## 8. Verification

| What | How | Result |
|---|---|---|
| Upper bound, k ≥ 1 (Prop. 5.1(b)), every box | Lean 4 + Mathlib, `GridHP.length_le_of_even` | compiles, axioms: propext, Classical.choice, Quot.sound |
| Upper bound, k = 0 (Prop. 5.1(a)), every box | Lean, `GridHP.length_le_of_odd` | same |
| S(D) = 2Σw closed form | Lean, `GridHP.sum_W` | same |
| M(2×3×4) = 101, both directions | Lean, `GridHP.box234` (`IsGreatest … 101`; explicit path checked by kernel `decide`) | same |
| Formula vs exact optimum | Held–Karp subset DP in C on raw L1 distances, all 59 sorted boxes with N ≤ 27, dimensions 1–4 | 0 mismatches |
| Constructions of §6 | `construct.py` builds the ordering, `check.py` checks permutation + length from raw coordinates: all 43,597 boxes with N ≤ 4000; all 6,417 boxes with sides ≤ 9, N ≤ 60,000; 21 further boxes up to N = 132,600 and dimension 14, including unsorted side orders | 0 failures |
| Constructions, second implementation | `experiments/review/construct_from_text.py`, written by a separate reviewing agent from the text of §6 only, with random choices wherever the text leaves them free: all sorted boxes with N ≤ 1500 and all side orders for N ≤ 120 | 26,424 runs, 0 failures |
| Optimal orderings (§7), Prop. 5.1(c) | `experiments/review/brute.py`: enumeration / counting DP on 37 boxes with N ≤ 20; search for loss-free paths between the two middle vertices of 2 × n, n = 3,…,13 | descriptions exact; no such path |
| Known results recovered | paths, hypercubes (A271771), all rectangles of Yuan's Theorem 1.1 within N ≤ 27, published 3D values 2×2×2 = 18, 2×2×3 = 37, 2×3×3 = 65, 2×2×4 = 58, 2×2×5 = 85 | agree |

Not formalised: Proposition 5.1(c) (the 2 × odd exception — a known two-dimensional case) and the
constructions of §6 for general boxes. For these the evidence is the written proof plus the computations
above. The Lean statements use coordinates 0,…,nᵢ−1 and a Hamiltonian path as a bijection
`p : Fin (m+1) → (∀ i, Fin (n i))`; `dist1` is the Manhattan distance, `S n` the number S(D), `E n` the
set of even sides.

The Lean file was compiled with Lean 4.33.1 against the Mathlib revision recorded in
`logs/lean_compile.log`; the compiler output is the five axiom reports and nothing else.

## 9. Selected new values

| D | S | k | M(D) | κ_r |
|---|---|---|---|---|
| 2×3×4 | 104 | 2 | 101 | 1 |
| 2×3×5 | 142 | 1 | 141 | 0 |
| 2×4×4 | 160 | 3 | 154 | 3 |
| 3×3×4 | 168 | 1 | 167 | 0 |
| 3×4×4 | 256 | 2 | 253 | 1 |
| 3×4×5 | 344 | 1 | 343 | 0 |
| 4×5×6 | 888 | 2 | 885 | 1 |
| 3×3×3 | 108 | 0 | 107 | 1 |
| 4×4×4 | 384 | 3 | 378 | 3 |
| 5×5×5 | 900 | 0 | 899 | 1 |
| 2×2×3×3 | 168 | 2 | 165 | 1 |
| 2×3×4×5 | 808 | 2 | 805 | 1 |
| 3×3×3×3 | 432 | 0 | 431 | 1 |
| 4×4×4×4 | 2048 | 4 | 2037 | 7 |

(2×3×4, 3×3×3, 2×2×2×3 = 98 and the other boxes with N ≤ 27 are confirmed by the exact DP.)

## 10. Novelty assessment (cautious)

What I could establish: the problem was posed as open in the body of a paper dated 15 November 2026; the
general formula is not in that paper, in Fried's papers, in OEIS (A179094 covers squares only; the cube
sequence 18, 107, 378, 899 is absent), on MathWorld, in the 11,381 arXiv records of 5 Sep – 7 Dec 2026 in
nine combinatorics/CS categories, on GitHub (repository and code search), or in ten web searches with
different phrasings (max-TSP, taxicab, disorder number, anti-Gray code, follow-ups to Yuan).

What limits the claim:

- Yuan's paper already observes numerically that its three-dimensional data fit κ₃ = 2^{k−1} − 1. New
  here are the proof, all dimensions, the all-odd case, the description of extremal orderings and the
  formal verification — not the guess for r = 3, k ≥ 1.
- The technique is standard for L1 max-TSP: measuring from the median and alternating between opposite
  quadrants goes back at least to Fekete (1999) and Barvinok et al. (2003), and is competitive-programming
  folklore. Anyone who brings that viewpoint to the question gets the upper bound in a few lines. The
  author, or a reader of the three-week-old preprint, may well have it already, unpublished.
- Searches cannot see work in preparation, non-indexed notes, or literature in which the result is a
  remark under another name.

Scientific value: modest. It closes a cleanly posed problem completely, unifies four earlier results with
a half-page argument, and explains why the coordinate-wise method stops working in dimension three.

## 11. Remaining uncertainties

1. The constructions (§6) are not machine-checked in general; they are proved on paper and tested in
   50,035 runs (the first two families of §8 overlap). An error there would have to be invisible in every
   box with N ≤ 4000. The sign sequences of Lemma 6.1 were checked directly for q ≤ 10 (`lemma_check.py`).
2. Proposition 5.1(c) is proved on paper only; it agrees with the published two-dimensional theorem, with
   the exact DP for 2×3, …, 2×13, and with an exhaustive search for the excluded paths for n ≤ 13.
3. The identification with Yuan's κ_r rests on formula (6) of the preprint as reproduced in §1 (read from
   the arXiv HTML of v1); the Theorem itself does not depend on it.
4. Novelty: see §10.

## 12. Reproduction

    cd alpha-research/experiments/gridhp
    clang -O3 -march=native -o heldkarp heldkarp.c
    python3 run_all.py 22            # exact DP vs formula, N ≤ 22      (seconds)
    python3 run_all.py 27 23         # N = 23..27                        (≈2 min, ≤ 7.2 GB RAM)
    python3 check.py 4000            # constructions, all boxes N ≤ 4000 (≈2 min)
    python3 check.py 60000 9         # sides ≤ 9, N ≤ 60000              (≈5 min)
    python3 check.py --box 2 3 4     # one box

    # Lean (from any Lake project with Mathlib built, Lean 4.33.1):
    lake env lean /path/to/alpha-research/lean/GridHP.lean

Files: `experiments/gridhp/{heldkarp.c, formula.py, run_all.py, construct.py, check.py}`,
`lean/GridHP.lean`, logs in `logs/{heldkarp_le22, heldkarp_23_27, construct_check, lean_compile}.log`,
candidate ledger in `ledger/ledger.md`. Only the Python standard library is needed.

## References

1. J. Yuan, The maximum length of a Hamiltonian path in the grid graph P_m × P_n, arXiv:2611.19908 (2026).
2. S. Fried, On a conjecture of McNeil, arXiv:2208.03788; The disorder number of a graph (v2 of the same
   preprint); journal version in Math. Commun.
3. L. Bulteau, S. Giraudo, S. Vialette, Disorders and permutations, CPM 2021.
4. M. Dominus, Mathematics Stack Exchange question 315544 (2013); OEIS A271771.
5. OEIS A179094 (McNeil), maximal total distance of a tour of the n × n grid points.
6. S. P. Fekete, Simplicity and hardness of the maximum traveling salesman problem under geometric
   distances, SODA 1999.
7. A. Barvinok, S. P. Fekete, D. S. Johnson, A. Tamir, G. J. Woeginger, R. Woodroofe, The geometric
   maximum traveling salesman problem, J. ACM 50 (2003).
