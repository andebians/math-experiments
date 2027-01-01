import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The classification for an abstract smooth proper curve

Here a curve is an integral scheme `C` over `Spec ℂ`, proper and smooth of relative dimension one
(`Model`, `PresentsCurve`). `constants C` embeds `ℂ` into the function field, and `genus C` is the
dimension of the space of global differentials, given as compatible families of Kähler differentials
on the affine open sets. The functions `r i` generate the function field and satisfy the distance
equations. `PartA` and `PartB` are parts (a) and (b) of the classification in this setting; they are
proved in `DistanceCurves/Generic/Main.lean`. The passage to irreducible curves in `ℂⁿ` is made in
`DistanceCurves/Plane.lean` and `DistanceCurves/Axis.lean`.

The modules in `DistanceCurves/Generic` were first developed in the directory `experiments/017/direct`
of the repository andebians/math-experiments. Each of its small files is now one section, named after
the file; the declarations keep their names.
-/

set_option autoImplicit false

/-! ### Geometry017.Genus -/

section
-- Adapted from constantterm/gln, Challenge.lean 29401–29439, Apache-2.0.
-- Isolated namespace and imports for Lean v4.33.1. No proof objects from gln.
noncomputable section

namespace Geometry017

open CategoryTheory AlgebraicGeometry Opposite
variable {K : Type} [Field K]
section genus

variable (X : Over (Spec (.of K)))

def Fn (U : X.left.Opens) : Type := Γ(X.left, U)

instance instCommRingFn (U : X.left.Opens) : CommRing (Fn X U) := inferInstanceAs (CommRing Γ(X.left, U))

instance instAlgebraFn (U : X.left.Opens) : Algebra K (Fn X U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ X.hom.appLE ⊤ U le_top).hom.toAlgebra

def res {U V : X.left.Opens} (h : V ≤ U) : Fn X U →ₐ[K] Fn X V :=
  { (X.left.presheaf.map (homOfLE h).op).hom with
    commutes' := fun a => congr($(X.hom.appLE_map (le_top : U ≤ X.hom ⁻¹ᵁ ⊤) (homOfLE h).op) ((Scheme.ΓSpecIso (.of K)).inv a)) }

def resForm {U V : X.left.Opens} (h : V ≤ U) : Ω[Fn X U⁄K] →ₗ[K] Ω[Fn X V⁄K] :=
  letI := (res X h).toAlgebra
  haveI : IsScalarTower K (Fn X U) (Fn X V) := .of_algHom (res X h)
  (KaehlerDifferential.map K K (Fn X U) (Fn X V)).restrictScalars K

def forms : Submodule K (∀ U : X.left.affineOpens, Ω[Fn X U⁄K]) where
  carrier := {ω | ∀ (U V : X.left.affineOpens) (h : V.1 ≤ U.1), resForm X h (ω U) = ω V}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb U V h := by rw [Pi.add_apply, map_add, ha, hb, Pi.add_apply]
  smul_mem' c _ ha U V h := by rw [Pi.smul_apply, map_smul, ha, Pi.smul_apply]

def genus : Cardinal := Module.rank K (forms X)

end genus
end Geometry017
end
end

/-! ### Geometry017.Distances -/

section
noncomputable section
namespace Geometry017
open scoped ComplexConjugate
-- Definitions from Experiment 008, CrossDist/Moebius.lean, in a separate namespace.
structure LineOrCircle where
  c₃ : ℝ
  c₀ : ℝ
  B : ℂ
  nondeg : c₃ * c₀ < Complex.normSq B

namespace LineOrCircle

variable (Γ : LineOrCircle)

/-- The points of the line or circle. -/
def carrier : Set ℂ :=
  {ζ | Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ = 0}

/-- The reflection in the line, respectively the inversion in the circle (with the junk value
`0 / 0 = 0` at the centre of a circle). -/
noncomputable def sigma (ζ : ℂ) : ℂ :=
  -(Γ.B * conj ζ + Γ.c₀) / (Γ.c₃ * conj ζ + conj Γ.B)

/-- The centre of the circle (meaningful if `c₃ ≠ 0`). -/
noncomputable def centre : ℂ := -Γ.B / Γ.c₃

/-- Definition 1.1 of the note: the set `A` is *adapted* to the line `Γ` if all its points
outside `Γ` belong to two pairs of mirror images, and to the circle `Γ` if all its points outside
`Γ` are the centre or belong to one pair of inverse points. -/
def Adapted (A : Set ℂ) : Prop :=
  (Γ.c₃ = 0 ∧ ∃ p q : ℂ, A \ Γ.carrier ⊆ {p, Γ.sigma p, q, Γ.sigma q}) ∨
  (Γ.c₃ ≠ 0 ∧ ∃ p : ℂ, p ≠ Γ.centre ∧ A \ Γ.carrier ⊆ {Γ.centre, p, Γ.sigma p})
end LineOrCircle

variable {K : Type} [Field K] {n : ℕ}
def Lift (u v r : Fin n → K) (x y : K) : Prop :=
  ∀ i, r i ^ 2 = (x - u i)^2 + (y - v i)^2

def Signed (u r : Fin n → K) : Prop :=
  ∃ t : K, ∃ e : Fin n → K, (∀ i, e i = 1 ∨ e i = -1) ∧
    ∀ i, r i = e i * (t - u i)

theorem signed_iff (u r : Fin n → K) :
    Signed u r ↔ ∃ t, Lift u (fun _ => 0) r t 0 := by
  constructor
  · rintro ⟨t,e,he,hr⟩
    refine ⟨t, fun i => ?_⟩
    rcases he i with h | h
    · simp [hr i, h]
    · simp [hr i, h]
      ring
  · rintro ⟨t,ht⟩
    have h : ∀ i, ∃ s : K, (s = 1 ∨ s = -1) ∧ r i = s * (t - u i) := by
      intro i
      have hi : r i ^ 2 = (t - u i)^2 := by simpa using ht i
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    choose e he hr using h
    exact ⟨t,e,he,hr⟩

def area (u v : Fin n → K) (i j k : Fin n) : K :=
  (u j - u i)*(v k - v i) - (u k - u i)*(v j - v i)

variable [CharZero K] {u r : Fin n → K} {i j : Fin n}

theorem axis_unique (ha : u i ≠ u j) {x q t p : K}
    (h : ∀ l, r l ^ 2 = (x-u l)^2 + q) (g : ∀ l, r l ^ 2 = (t-u l)^2 + p) :
    x = t ∧ q = p := by
  have e : x = t := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination h i - g i - h j + g j
  subst t
  exact ⟨rfl, add_left_cancel ((h i).symm.trans (g i))⟩

end Geometry017
end
end

/-! ### Geometry017 -/

section
noncomputable section
namespace Geometry017
open CategoryTheory AlgebraicGeometry
abbrev Model := Over (Spec (.of ℂ))

variable (X : Model) [IsIntegral X.left]
def constants : ℂ →+* X.left.functionField :=
  letI : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary X.left, by simp⟩⟩
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ ⊤ le_top ≫
    X.left.germToFunctionField ⊤).hom

variable {n : ℕ}
def PresentsCurve (r : Fin n → X.left.functionField) : Prop :=
  IsProper X.hom ∧ SmoothOfRelativeDimension 1 X.hom ∧
  (∃ i, ∀ c : ℂ, r i ≠ constants X c) ∧
  Subfield.closure (Set.range (constants X) ∪ Set.range r) = ⊤

def OnComplexification (L : LineOrCircle) (x y : X.left.functionField) : Prop :=
  constants X L.c₃ * (x^2+y^2) + 2 * constants X L.B.re * x +
    2 * constants X L.B.im * y + constants X L.c₀ = 0

def Noncollinear (a : Fin n → ℂ) : Prop :=
  ∃ i j k, area (fun l => (a l).re) (fun l => (a l).im) i j k ≠ 0

/-- Part (a) of the classification for a smooth proper curve `C`. Proved as the first component of
`Geometry017.Direct.classification_complete`. -/
def PartA : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ), 8 ≤ m → Function.Injective a → Noncollinear a →
  ∀ (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField),
  PresentsCurve C r → ∀ x y,
  Lift (fun i => constants C (a i).re) (fun i => constants C (a i).im) r x y →
  (genus C ≤ 1 ↔ ∃ L : LineOrCircle, L.Adapted (Set.range a) ∧ OnComplexification C L x y)

/-- Part (b) of the classification for a smooth proper curve `C`; `q` takes the place of `y ^ 2`,
because `y` need not belong to the function field. Proved as the second component of
`Geometry017.Direct.classification_complete`. -/
def PartB : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
  ∀ (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField),
  PresentsCurve C r →
  (∃ x q : C.left.functionField, ∀ i, r i ^ 2 = (x - constants C (a i))^2 + q) →
  (genus C ≤ 1 ↔ Signed (fun i => constants C (a i)) r)

def Classification : Prop := PartA ∧ PartB

end Geometry017
end
end
