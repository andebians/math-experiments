import DistanceFields.PlanarSharp
import DistanceFields.CubicEdges
import DistanceFields.CubicInfinite
import DistanceFields.CubicEnlarge
import DistanceFields.Supplements
import DistanceFields.Prescribed
import DistanceFields.HexagonFamily
import DistanceFields.Basic
import DistanceFields.Linear
import DistanceFields.Pencil
import DistanceFields.Transfer
import DistanceFields.Normal
import DistanceFields.Geometry
import DistanceFields.Main
import DistanceFields.Examples
import DistanceFields.Quadric
import DistanceFields.Defect
import DistanceFields.Dense
import DistanceFields.Sides
import DistanceFields.Poles
import DistanceFields.Converse

/-!
# DistanceFields

Lean 4 package accompanying the manuscript *Sharp degree bounds for fields of squared distances in
complete bipartite configurations* (Math Experiments 015, `paper/note.pdf`).

* `DistanceFields/Basic.lean`: the first formalisation (certificates for coefficient recovery,
  `two_sided`, the specialisation lemma `specialization`) and the hexagon example.
* `DistanceFields/Linear.lean`: `ℚ`-linear functionals on `ℝ` and the rank transfer.
* `DistanceFields/Pencil.lean`: the real-root lemma for a symmetric pencil with a positive
  semidefinite member, bordered pencils, and the existence of a nonvanishing bordered determinant.
* `DistanceFields/Transfer.lean`: a functional `L` with `L (t v) = τ L v` produces a kernel vector
  of the bordered pencil at `τ`.
* `DistanceFields/Normal.lean`: the theorem in normal form (`normal_main`).
* `DistanceFields/Geometry.lean`: polynomial functions of degree at most two, the defect, squared
  distances, the distance field, and the invariance of the defect needed here.
* `DistanceFields/Main.lean`: the reduction of point sets to the normal form and the proofs of the
  statements below.
* `DistanceFields/Examples.lean`: two rectangles with a transcendental squared distance, and the
  field of the hexagon example.
* `DistanceFields/Quadric.lean`: coefficient form of polynomial functions of degree at most two;
  the functions vanishing on an ellipsoid cylinder (`ell_real`) and on a sign box (`box_real`).
* `DistanceFields/Defect.lean`: monotonicity of the defect, thinning (`exists_defect_eq`), finite
  subsets with the same vanishing space, a criterion for affine spanning, and
  `finrank_quadFun`: the space of polynomial functions of degree at most two has dimension
  `(r + 1) (r + 2) / 2`.
* `DistanceFields/Dense.lean`: rational points are dense in a rational ellipsoid that has one
  rational point (`ell_dense`).
* `DistanceFields/Sides.lean`: the two point families of the converse construction, their
  defects, the rationality of the squared cross-distances and the field of squared distances.
* `DistanceFields/Poles.lean`: every totally real field of degree `k + 1 ≥ 2` has a generator
  `θ` with `θ + ∑ ρ_i / (θ - s_i) ∈ ℚ` for rational poles `s_i < θ` and positive rational
  residues `ρ_i`, one of them a square (`exists_poles`).
* `DistanceFields/IntegerCubic.lean` and `DistanceFields/Cubic*.lean`: the integer-length
  construction and the infinitude of pairwise nonisomorphic cubic fields (Theorem 5).
* `DistanceFields/Converse.lean`: Theorem 2 (`converse`).
* `DistanceFields/Audit.lean`: `#print axioms` for the statements below and the main lemmas.

* `DistanceFields/CubicEdges.lean`: exact length set and minimum cardinalities.
* `DistanceFields/CubicEnlarge.lean`: the optional sixth point of Theorem 5.
* `DistanceFields/Planar*.lean`: Theorem 6 and the sharp quartic example.
* `DistanceFields/Prescribed.lean`: Theorem 3 for every `r ≥ 2` with both defects prescribed.
* `DistanceFields/HexagonFamily.lean`: Theorem 4, the infinite family of quadratic fields.
* `DistanceFields/Supplements.lean`: the exact small example of Theorem 5 and the finite example
  attaining the bound of Theorem 6.

This file restates the formalised results of the manuscript in one place.  Each proof refers to the
theorem that proves it.  To check what is proved it suffices to read this file and the definitions
it uses: `DistanceFields.hcoord`, `quadFun`, `vanishing`, `defect`, `sqDist` and `distField` in
`DistanceFields/Geometry.lean` (`affFun` there is used only in proofs), `Hexagons.A`, `B`, `dot`, `point`, `d2`, `R`, `U` in
`DistanceFields/Basic.lean`, `Hexagons.verts`, `Hexagons.field` in
`DistanceFields/Examples.lean`, and `HexagonFamily.hexagon` in `DistanceFields/HexagonFamily.lean`.

All six numbered theorems are formalised.  Not formalised: the explicit family of Section 6,
Example 9.1, the Ivory interpretation, the supplementary cyclic example, the comparison with
planar flexibility, and the equality `K = ℚ(t)` of Proposition 3.4.
-/

namespace DistanceFields.Paper

open DistanceFields Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 1 of the manuscript, part 2** (part 1 is `theorem_1_part_1`).  Let `A` and `B` be
subsets of `ℝ^ι`, each affinely spanning, such that the squared distance between every point of
`A` and every point of `B` is rational.  Suppose that the polynomial functions of degree at most
two vanishing on `A` form a space of dimension at most one (`defect A ≤ 1`).  Then the field
generated over `ℚ` by all squared distances between points of `A ∪ B` is finite over `ℚ`, of
degree at most `1 + min (r, δ(B))` with `r = Fintype.card ι`, and it is totally real: every ring
homomorphism from it to `ℂ` takes real values. -/
theorem theorem_1 (A B : Set (ι → ℝ)) (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) (dA : defect A ≤ 1) :
    FiniteDimensional ℚ (distField A B) ∧
      Module.finrank ℚ (distField A B) ≤ 1 + min (Fintype.card ι) (defect B) ∧
      ∀ σ : distField A B →+* ℂ, ∀ x, (σ x).im = 0 :=
  main_theorem A B hA hB cross dA

/-- **Theorem 1, part 1.**  If no nonzero polynomial function of degree at most two vanishes on
`A`, or none vanishes on `B`, the distance field is `ℚ`.  Nothing is assumed about the defect of
the other set. -/
theorem theorem_1_part_1 (A B : Set (ι → ℝ)) (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) (h0 : defect A = 0 ∨ defect B = 0) :
    distField A B = ⊥ :=
  defect_zero A B hA hB cross h0

/-- **Theorem 1 for subsets of `EuclideanSpace ℝ ι`** with Mathlib's distance.  The sets
`WithLp.ofLp '' A` are the same point sets, read in the coordinates `ι → ℝ`; by
`DistanceFields.sqDist_ofLp` the generators of the field are the squares `dist p q ^ 2`. -/
theorem theorem_1_euclidean (A B : Set (EuclideanSpace ℝ ι)) (hA : affineSpan ℝ A = ⊤)
    (hB : affineSpan ℝ B = ⊤) (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, dist a b ^ 2 = q)
    (dA : defect (WithLp.ofLp '' A) ≤ 1) :
    FiniteDimensional ℚ (distField (WithLp.ofLp '' A) (WithLp.ofLp '' B)) ∧
      Module.finrank ℚ (distField (WithLp.ofLp '' A) (WithLp.ofLp '' B)) ≤
        1 + min (Fintype.card ι) (defect (WithLp.ofLp '' B)) ∧
      ∀ σ : distField (WithLp.ofLp '' A) (WithLp.ofLp '' B) →+* ℂ, ∀ x, (σ x).im = 0 :=
  main_euclidean A B hA hB cross dA

/-- The number `N` of the manuscript: the space of polynomial functions of degree at most two on
`ℝ^ι` has dimension `(r + 1) (r + 2) / 2`, `r = Fintype.card ι`.  So `defect S` is `N` minus the
rank of evaluation on `S`. -/
theorem dim_quadFun :
    Module.finrank ℝ (quadFun ι) = (Fintype.card ι + 1) * (Fintype.card ι + 2) / 2 :=
  finrank_quadFun

/-- **Theorem 2 of the manuscript.**  Let `r ≥ 2`, let `δ ≤ N - r - 1` with
`N = (r + 1) (r + 2) / 2`, and let `F ⊆ ℝ` be a number field all of whose embeddings into `ℂ`
are real, of degree at most `1 + min (r, δ)`.  Then there are finite sets `A`, `B` in `ℝ^r`,
each affinely spanning, with rational squared cross-distances, `defect A = 1`, `defect B = δ`,
and such that the field generated by all squared distances is exactly `F`.  The hypothesis on
`F` is the conclusion of `theorem_1`, so the two theorems together determine the fields that
occur at first defect one. -/
theorem theorem_2 (r : ℕ) (hr : 2 ≤ r) (δ : ℕ) (hδ : δ + r + 1 ≤ (r + 1) * (r + 2) / 2)
    (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (htr : ∀ σ : F →+* ℂ, ∀ x, (σ x).im = 0) (hdeg : Module.finrank ℚ F ≤ 1 + min r δ) :
    ∃ A B : Set (Fin r → ℝ), A.Finite ∧ B.Finite ∧ affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) ∧ defect A = 1 ∧ defect B = δ ∧
      distField A B = F := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  exact converse δ (by simpa using hδ) F htr (by simpa using hdeg)

/-- **Lemma 3.2 of the manuscript** (real roots of a pencil), in real and imaginary parts.  Let
`M₁` be symmetric, `M₀ + t M₁` positive semidefinite for some real `t`, and the determinant of
the pencil not identically zero.  If `x + i y ≠ 0` lies in the kernel of `M₀ + (a + i b) M₁`,
then `b = 0`. -/
theorem lemma_3_2 {n : Type} [Fintype n] [DecidableEq n] {M₀ M₁ : Matrix n n ℝ} (h₁ : M₁ᵀ = M₁)
    {t a b : ℝ} (psd : (M₀ + t • M₁).PosSemidef) {x y : n → ℝ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hre : (M₀ + a • M₁) *ᵥ x - b • (M₁ *ᵥ y) = 0)
    (him : (M₀ + a • M₁) *ᵥ y + b • (M₁ *ᵥ x) = 0)
    (nz : ∃ u : ℝ, (M₀ + u • M₁).det ≠ 0) : b = 0 :=
  pencil_real h₁ psd hxy hre him nz

/-- **Section 8, the hexagon example.**  The vertices are `point R (A i)` and `point U (B j)`,
where `point a p = (a p₁ / 2, a p₂ √3 / 2)`.  Since `dot (A i) (A i) = 4` and
`dot (B j) (B j) = 12`, the first hexagon has radius `R` and the second has radius `√3 · U`.
Every squared distance between a vertex of the first and a vertex of the second is `7²`, `13²`
or `17²`. -/
theorem hexagons_cross (i j : Fin 6) :
    let d := Hexagons.d2 (Hexagons.point Hexagons.R (Hexagons.A i))
      (Hexagons.point Hexagons.U (Hexagons.B j))
    d = 7 ^ 2 ∨ d = 13 ^ 2 ∨ d = 17 ^ 2 :=
  Hexagons.cross i j

/-- **Section 8.**  The squared distance between a vertex of the first hexagon and a vertex of
the second is `169 - 20 * dot (A i) (B j)`.  So the values `dot = 6, 0, -6` of `hexagons_count`
are the squared distances `7² = 49`, `13² = 169` and `17² = 289`. -/
theorem hexagons_sq (i j : Fin 6) :
    Hexagons.d2 (Hexagons.point Hexagons.R (Hexagons.A i))
      (Hexagons.point Hexagons.U (Hexagons.B j)) =
      169 - 20 * (Hexagons.dot (Hexagons.A i) (Hexagons.B j) : ℝ) := by
  rw [Hexagons.formula, Hexagons.data.1 i, Hexagons.data.2.1 j, Hexagons.radii.1,
    Hexagons.radii.2.1, mul_assoc (2 : ℝ) Hexagons.R Hexagons.U, Hexagons.radii.2.2]
  push_cast
  ring

/-- **Section 8.**  Each of the three values of `dot (A i) (B j)`, that is by `hexagons_sq` each
of the three squared cross-distances `49`, `169`, `289`, occurs for exactly twelve of the 36
pairs. -/
theorem hexagons_count :
    (Finset.univ.filter fun ij : Fin 6 × Fin 6 =>
        Hexagons.dot (Hexagons.A ij.1) (Hexagons.B ij.2) = 6).card = 12 ∧
    (Finset.univ.filter fun ij : Fin 6 × Fin 6 =>
        Hexagons.dot (Hexagons.A ij.1) (Hexagons.B ij.2) = 0).card = 12 ∧
    (Finset.univ.filter fun ij : Fin 6 × Fin 6 =>
        Hexagons.dot (Hexagons.A ij.1) (Hexagons.B ij.2) = -6).card = 12 :=
  Hexagons.count

/-- **Section 8.**  All squared distances between two different vertices of the same hexagon are
irrational. -/
theorem hexagons_internal (i j : Fin 6) (hne : i ≠ j) :
    Irrational (Hexagons.d2 (Hexagons.point Hexagons.R (Hexagons.A i))
      (Hexagons.point Hexagons.R (Hexagons.A j))) ∧
    Irrational (Hexagons.d2 (Hexagons.point Hexagons.U (Hexagons.B i))
      (Hexagons.point Hexagons.U (Hexagons.B j))) :=
  Hexagons.internal i j hne

/-- **Theorem 3 of the manuscript.**  Let `r ≥ 2` and let `δA`, `δB` lie between `2` and
`N - r - 1`, `N = (r + 1) (r + 2) / 2`.  There are finite sets in `ℝ^r`, each affinely spanning,
with rational squared cross-distances and with defects exactly `δA` and `δB`, whose distance field
contains a transcendental number. -/
theorem theorem_3 (r : ℕ) (hr : 2 ≤ r) (δA δB : ℕ) (hA : 2 ≤ δA) (hB : 2 ≤ δB)
    (hA' : δA + r + 1 ≤ (r + 1) * (r + 2) / 2) (hB' : δB + r + 1 ≤ (r + 1) * (r + 2) / 2) :
    ∃ A B : Set (Fin r → ℝ), A.Finite ∧ B.Finite ∧ affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) ∧ defect A = δA ∧ defect B = δB ∧
      ∃ x ∈ distField A B, Transcendental ℚ x :=
  Prescribed.transcendental (by simpa using hr) δA δB hA hB (by simpa using hA')
    (by simpa using hB')

/-- **Theorem 3 of the manuscript in the plane**, as an existence statement.  There are two
finite sets in the plane, each affinely spanning, with rational squared cross-distances, each
lying on two independent quadrics (`2 ≤ defect`), such that the distance field contains a
transcendental number.  So no bound as in `theorem_1` holds when both defects are at least two.
The statement asserts neither the cardinalities nor the exact defects; the proof takes the four
corners of a rectangle on each side. -/
theorem theorem_3_plane :
    ∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) ∧ 2 ≤ defect A ∧ 2 ≤ defect B ∧
      ∃ x ∈ distField A B, Transcendental ℚ x :=
  Dixon.transcendental_example

/-- **Section 8.**  The field generated by all squared distances between the twelve vertices of
the two hexagons is `ℚ(√9361)`, a quadratic field. -/
theorem hexagons_field :
    Hexagons.field = IntermediateField.adjoin ℚ {Real.sqrt 9361} ∧
      Module.finrank ℚ Hexagons.field = 2 :=
  ⟨Hexagons.field_eq, Hexagons.field_degree⟩

/-- **Theorem 4 of the manuscript.**  `HexagonFamily.hexagon ρ φ` is the regular hexagon with
centre `0`, circumradius `ρ` and a vertex in direction `φ`, that is the set of the points
`(ρ cos (φ + k π / 3), ρ sin (φ + k π / 3))`, `k = 0, …, 5`.  There is a sequence of pairwise
nonisomorphic quadratic fields `K i ⊆ ℝ` such that each `K i` is the field of all squared distances
of two such hexagons with radii `R > ϱ > 0`, the second rotated by `π / 6`.  Both hexagons span and
have defect one, that is evaluation rank five.  The cross-distances are positive integers, and all
nonzero squared distances inside each hexagon are irrational. -/
theorem theorem_4 :
    ∃ K : ℕ → IntermediateField ℚ ℝ,
      (∀ i, (∃ R ϱ : ℝ, 0 < ϱ ∧ ϱ < R ∧
        affineSpan ℝ (HexagonFamily.hexagon R 0) = ⊤ ∧
        affineSpan ℝ (HexagonFamily.hexagon ϱ (Real.pi / 6)) = ⊤ ∧
        defect (HexagonFamily.hexagon R 0) = 1 ∧
        defect (HexagonFamily.hexagon ϱ (Real.pi / 6)) = 1 ∧
        (∀ x ∈ HexagonFamily.hexagon R 0, ∀ y ∈ HexagonFamily.hexagon ϱ (Real.pi / 6),
          ∃ l : ℕ, 0 < l ∧ sqDist x y = (l : ℝ) ^ 2) ∧
        (∀ x ∈ HexagonFamily.hexagon R 0, ∀ y ∈ HexagonFamily.hexagon R 0, x ≠ y →
          Irrational (sqDist x y)) ∧
        (∀ x ∈ HexagonFamily.hexagon ϱ (Real.pi / 6),
          ∀ y ∈ HexagonFamily.hexagon ϱ (Real.pi / 6), x ≠ y → Irrational (sqDist x y)) ∧
        distField (HexagonFamily.hexagon R 0) (HexagonFamily.hexagon ϱ (Real.pi / 6)) = K i) ∧
        Module.finrank ℚ (K i) = 2) ∧
      ∀ i j, i ≠ j → IsEmpty (K i ≃+* K j) :=
  HexagonFamily.infinitely_many

/-- Theorem 5. The minimal configuration in infinitely many isomorphism classes. -/
theorem theorem_5 :
    ∃ K : ℕ → IntermediateField ℚ ℝ,
      (∀ i, (∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
        affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
        distField A B = K i ∧ ∀ u ∈ A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
        Module.finrank ℚ (K i) = 3 ∧ (∀ σ : K i →+* ℂ, ∀ x, (σ x).im = 0)) ∧
      ∀ i j, i ≠ j → IsEmpty (K i ≃+* K j) :=
  IntegerCubic.infinitely_many

/-- Theorem 5, the enlargement.  In each configuration of the sequence a sixth point can be added
to the first set.  Defect, field and integrality of the cross-distances are unchanged. -/
theorem theorem_5_six_points :
    ∃ K : ℕ → IntermediateField ℚ ℝ,
      (∀ i, (∃ (A B : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ),
        (A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
        affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
        distField A B = K i ∧ ∀ u ∈ A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
        p ∉ A ∧ defect (insert p A) = 1 ∧ distField (insert p A) B = K i ∧
        ∀ u ∈ insert p A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
        Module.finrank ℚ (K i) = 3 ∧ (∀ σ : K i →+* ℂ, ∀ x, (σ x).im = 0)) ∧
      ∀ i j, i ≠ j → IsEmpty (K i ≃+* K j) :=
  IntegerCubic.infinitely_many_six

/-- Theorem 5, minimality.  Evaluation rank five needs five points and rank four needs four: a
finite planar set `S` has at least `6 - defect S` points. -/
theorem theorem_5_minimal (S : Set (Fin 2 → ℝ)) (hs : S.Finite) : 6 ≤ defect S + S.ncard :=
  IntegerCubic.min_size S hs

/-- Theorem 5, the small example.  One configuration of this shape with a cubic field has
exactly the cross-distances `1, 4, 6, 7, 8`. -/
theorem theorem_5_example :
    ∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
      Module.finrank ℚ (distField A B) = 3 ∧
      {l : ℝ | ∃ u ∈ A, ∃ v ∈ B, l = Real.sqrt (sqDist u v)} = {1, 4, 6, 7, 8} :=
  IntegerCubic.example_exact

/-- **Theorem 6 of the manuscript.**  The embedding of `Fin 5` says that the set has at least five
points; it may be infinite, and the two sets may overlap.  In degree four the field is generated by
two real numbers with rational squares, that is, it is biquadratic. -/
theorem theorem_6 (A B : Set (Fin 2 → ℝ)) (ha : affineSpan ℝ A = ⊤) (hb : affineSpan ℝ B = ⊤)
    (five : Nonempty (Fin 5 ↪ A) ∨ Nonempty (Fin 5 ↪ B))
    (cross : ∀ x ∈ A, ∀ y ∈ B, ∃ q : ℚ, sqDist x y = q) :
    FiniteDimensional ℚ (distField A B) ∧ Module.finrank ℚ (distField A B) ≤ 4 ∧
    (∀ σ : distField A B →+* ℂ, ∀ x, (σ x).im = 0) ∧
    (Module.finrank ℚ (distField A B) = 4 →
      ∃ u v : ℝ, u^2 ∈ (⊥ : IntermediateField ℚ ℝ) ∧ v^2 ∈ (⊥ : IntermediateField ℚ ℝ) ∧
        distField A B = IntermediateField.adjoin ℚ {u,v}) := by
  rcases five with ⟨⟨five⟩⟩ | ⟨⟨five⟩⟩
  · exact Planar.bound A B ha hb five cross
  · have comm : distField A B = distField B A := by unfold distField; rw [Set.union_comm]
    rw [comm]
    exact Planar.bound B A hb ha five fun y hy x hx => by
      obtain ⟨q, hq⟩ := cross x hx y hy
      exact ⟨q, by rw [sqDist_comm]; exact hq⟩

/-- Theorem 6, sharpness for finite sets.  Five points against three with rational squared
cross-distances and field `ℚ(√5, √7)` of degree four. -/
theorem theorem_6_sharp :
    ∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 3 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ z : ℚ, sqDist a b = z) ∧
      distField A B = IntermediateField.adjoin ℚ {Real.sqrt 5, Real.sqrt 7} ∧
      Module.finrank ℚ (distField A B) = 4 :=
  Planar.sharp_finite

/-- Theorem 6, sharpness with an infinite first set, three points in the second set and the same
field. -/
theorem theorem_6_sharp_infinite :
    ∃ A B : Set (Fin 2 → ℝ), A.Infinite ∧ B.Finite ∧ B.ncard = 3 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ z : ℚ, sqDist a b = z) ∧
      distField A B = IntermediateField.adjoin ℚ {Real.sqrt 5, Real.sqrt 7} ∧
      Module.finrank ℚ (distField A B) = 4 :=
  ⟨Planar.strip, Planar.anchors, Planar.sharp.1, by simp [Planar.anchors], Planar.anchors_card,
    Planar.sharp.2⟩

end DistanceFields.Paper
