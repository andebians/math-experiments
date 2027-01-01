import DistanceCurves.Axis
import DistanceCurves.Examples
import DistanceCurves.ModelExists
import DistanceCurves.Places
import DistanceCurves.Plane
import DistanceCurves.Steps
import DistanceCurves.Supplements

/-!
# Curves of genus at most one on distance varieties

The theorems of the paper, in the order of the paper. All definitions used in the statements are
in `DistanceCurves/Definitions.lean`; only Theorem 2 also uses the smooth proper curves and their
global differentials from `DistanceCurves/Generic/Statement.lean`. The main intermediate statements
of the paper are in `DistanceCurves/Steps.lean`.

`P 0, …, P (n-1)` are the anchors, points of the Euclidean plane `ℂ`. The distance variety
`distanceVariety P ⊆ ℂⁿ` consists of all `r` with `r i ^ 2 = (x - Re (P i))² + (y - Im (P i))²`
for some complex numbers `x`, `y`.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace DistanceCurves.Paper
variable {n : ℕ}

/-! ### Theorem 1: the classification -/

/-- **Theorem 1(a).** Let `n ≥ 8` anchors be distinct and not on a line. An irreducible curve on
the distance variety has geometric genus at most one if and only if it lies over the complex
points of a line or circle to which the set of anchors is adapted. -/
theorem theorem_1a (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P)
    (hA : ¬ Collinear ℝ (Set.range P)) (Z : AffineCurve n) (hZ : Z.points ⊆ distanceVariety P) :
    Z.geometricGenus ≤ 1 ↔
      ∃ Γ : LineOrCircle, Γ.Adapted (Set.range P) ∧ LiesOver P Z.points Γ.complexPoints :=
  genus_le_one_iff_liesOver hn P hP hA Z hZ

/-- In Theorem 1(a) the point `(x, y)` is determined by `r`, so that lying over `Γ` is a condition
on the image of the curve under a map `π` from the distance variety to `ℂ²`. -/
theorem theorem_1a_projection (P : Fin n → ℂ) (hA : ¬ Collinear ℝ (Set.range P))
    {r : Fin n → ℂ} (hr : r ∈ distanceVariety P) :
    ∃! p : ℂ × ℂ, HasDistances P p.1 p.2 r :=
  existsUnique_hasDistances P hA hr

/-- **Theorem 1(b)**, anchors `α i` on the real axis. The irreducible curves of geometric genus at
most one on the distance variety are exactly the lines `{(ε i (t - α i))ᵢ : t ∈ ℂ}`, where `ε` runs
through all families of signs. -/
theorem theorem_1b (hn : 8 ≤ n) (α : Fin n → ℝ) (hα : Function.Injective α) :
    {S : Set (Fin n → ℂ) | ∃ Z : AffineCurve n, Z.points = S ∧
      S ⊆ distanceVariety (fun i => (α i : ℂ)) ∧ Z.geometricGenus ≤ 1} =
      Set.range (signedLine α) :=
  lowGenus_eq_range_signedLine hn α hα

/-- There are `2ⁿ` such lines. -/
theorem theorem_1b_count (hn : 2 ≤ n) (α : Fin n → ℝ) (hα : Function.Injective α) :
    (Set.range (signedLine α)).ncard = 2 ^ n :=
  ncard_range_signedLine hn α hα

/-- **Theorem 1(b)** for anchors on an arbitrary line, with any coordinates `α i` along this line, that
is, real numbers with `|α i - α j| = dist (P i) (P j)`. Such numbers exist (`exists_axis_coordinates`).
The distance variety is the one of the anchors `α i` on the real axis, and the irreducible curves of
geometric genus at most one on it are the `2ⁿ` lines `{(ε i (t - α i))ᵢ : t ∈ ℂ}`. -/
theorem theorem_1b_collinear (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P)
    (hA : Collinear ℝ (Set.range P)) (α : Fin n → ℝ)
    (hα : ∀ i j, |α i - α j| = dist (P i) (P j)) :
    distanceVariety P = distanceVariety (fun i => (α i : ℂ)) ∧
      {S : Set (Fin n → ℂ) | ∃ Z : AffineCurve n, Z.points = S ∧
        S ⊆ distanceVariety P ∧ Z.geometricGenus ≤ 1} = Set.range (signedLine α) ∧
      (Set.range (signedLine α)).ncard = 2 ^ n := by
  have same := distanceVariety_eq_of_coordinates (by omega) P hP hA α hα
  have inj : Function.Injective α := fun i j h => hP (by
    have := hα i j
    rw [h, sub_self, abs_zero] at this
    exact dist_eq_zero.mp this.symm)
  exact ⟨same, by rw [same]; exact lowGenus_eq_range_signedLine hn α inj,
    ncard_range_signedLine (by omega) α inj⟩

/-- **Theorem 1(c).** If every line contains fewer than `n - 4` and every circle fewer than `n - 3`
of the `n ≥ 8` anchors, then the distance variety contains no irreducible curve of geometric genus
zero or one. -/
theorem theorem_1c (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P)
    (hl : ∀ Γ : LineOrCircle, Γ.IsLine → (Set.range P ∩ Γ.points).ncard < n - 4)
    (hc : ∀ Γ : LineOrCircle, ¬ Γ.IsLine → (Set.range P ∩ Γ.points).ncard < n - 3)
    (Z : AffineCurve n) (hZ : Z.points ⊆ distanceVariety P) : 1 < Z.geometricGenus :=
  one_lt_genus hn P hP hl hc Z hZ

/-! ### Theorem 2: the geometric genus is the genus of a smooth proper model -/

/-- **Theorem 2(a).** Every finite extension `K` of `ℂ(t)` is the function field of a smooth proper
integral curve over `ℂ`. -/
theorem theorem_2a (K : Type) [Field K] [Algebra ℂ K] (t : K) (ht : Transcendental ℂ t)
    [Module.Finite (IntermediateField.adjoin ℂ {t}) K] :
    ∃ (C : Geometry017.Model) (_ : IsIntegral C.left), IsProper C.hom ∧
      SmoothOfRelativeDimension 1 C.hom ∧
      ∃ e : K ≃+* C.left.functionField,
        ∀ c : ℂ, e (algebraMap ℂ K c) = Geometry017.constants C c :=
  exists_model K t ht

/-- **Theorem 2(b).** If the function field of a smooth proper integral curve `C` over `ℂ` is
isomorphic to `K` over `ℂ`, then the dimension of the space of global differentials on `C` is the
genus of `K`. The geometric genus of a curve `Z ⊆ ℂⁿ` is by definition the genus of its function
field. -/
theorem theorem_2b (K : Type) [Field K] [Algebra ℂ K] (C : Geometry017.Model)
    [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
    (e : K ≃+* C.left.functionField)
    (he : ∀ c : ℂ, e (algebraMap ℂ K c) = Geometry017.constants C c) :
    Geometry017.genus C = genus K := by
  let _ : Algebra ℂ C.left.functionField := (Geometry017.constants C).toAlgebra
  exact ((genus_congr (AlgEquiv.ofRingEquiv (f := e) he)).trans (genus_functionField C)).symm

/-- **Theorem 2(c).** A finite extension `K` of `ℂ(t)` has genus at most one if and only if it has a
nonzero derivation over `ℂ` that maps every valuation ring containing `ℂ` into itself. -/
theorem theorem_2c (K : Type) [Field K] [Algebra ℂ K] (t : K) (ht : Transcendental ℂ t)
    [Module.Finite (IntermediateField.adjoin ℂ {t}) K] :
    genus K ≤ 1 ↔ ∃ D : Derivation ℂ K K, D ≠ 0 ∧
      ∀ O : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O) → ∀ f ∈ O, D f ∈ O :=
  genus_le_one_iff_exists_derivation K t ht

/-- A model as in Theorem 2(b) exists for every irreducible curve. -/
theorem theorem_2_exists (Z : AffineCurve n) :
    ∃ (C : Geometry017.Model) (_ : IsIntegral C.left), IsProper C.hom ∧
      SmoothOfRelativeDimension 1 C.hom ∧
      ∃ e : Z.FunctionField ≃+* C.left.functionField,
        ∀ c : ℂ, e (algebraMap ℂ Z.FunctionField c) = Geometry017.constants C c := by
  obtain ⟨t, ht, fin⟩ := Z.exists_transcendental
  exact exists_model Z.FunctionField t ht

/-! ### Theorem 3: both alternatives occur -/

/-- **Theorem 3(a).** Over every line and every circle there is an irreducible curve on the
distance variety of anchors that do not lie on a line. By Theorem 1(a) its geometric genus is at
most one if `n ≥ 8` and the anchors are adapted to the line or circle. -/
theorem theorem_3a (P : Fin n → ℂ) (hA : ¬ Collinear ℝ (Set.range P)) (Γ : LineOrCircle) :
    ∃ Z : AffineCurve n, Z.points ⊆ distanceVariety P ∧ LiesOver P Z.points Γ.complexPoints :=
  exists_curve_over P hA Γ

/-- **Theorem 3(b).** The distance variety of `n ≥ 8` distinct anchors that do not lie on a line
also contains irreducible curves of geometric genus at least two. -/
theorem theorem_3b (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P)
    (hA : ¬ Collinear ℝ (Set.range P)) :
    ∃ Z : AffineCurve n, Z.points ⊆ distanceVariety P ∧ 1 < Z.geometricGenus :=
  exists_curve_of_higher_genus hn P hP hA

/-- **Theorem 3(c).** There are eight distinct anchors, not on a line, whose distance variety
contains an irreducible curve of geometric genus at most one. -/
theorem theorem_3c :
    ∃ P : Fin 8 → ℂ, Function.Injective P ∧ ¬ Collinear ℝ (Set.range P) ∧
      ∃ Z : AffineCurve 8, Z.points ⊆ distanceVariety P ∧ Z.geometricGenus ≤ 1 :=
  exists_noncollinear_with_low_genus

end DistanceCurves.Paper
