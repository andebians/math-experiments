import Geometry017.Genus
import Geometry017.Distances
import Mathlib.AlgebraicGeometry.FunctionField

set_option autoImplicit false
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

/-- 008 Theorem 1.2(a), at the generic point. Proved in `../direct/Complete017.lean` (`classification_complete`). -/
def PartA : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ), 8 ≤ m → Function.Injective a → Noncollinear a →
  ∀ (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField),
  PresentsCurve C r → ∀ x y,
  Lift (fun i => constants C (a i).re) (fun i => constants C (a i).im) r x y →
  (genus C ≤ 1 ↔ ∃ L : LineOrCircle, L.Adapted (Set.range a) ∧ OnComplexification C L x y)

/-- 008 Theorem 1.2(b), at the generic point, without assuming an initial lift on the axis.
Proved in `../direct/Complete017.lean` (`classification_complete`). -/
def PartB : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
  ∀ (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField),
  PresentsCurve C r →
  (∃ x q : C.left.functionField, ∀ i, r i ^ 2 = (x - constants C (a i))^2 + q) →
  (genus C ≤ 1 ↔ Signed (fun i => constants C (a i)) r)

def Classification : Prop := PartA ∧ PartB

theorem projection_unique {a : Fin n → ℂ} (ha : Noncollinear a)
    {r : Fin n → X.left.functionField} {x y s t : X.left.functionField}
    (h : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y)
    (g : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r s t) :
    x = s ∧ y = t := by
  obtain ⟨i,j,k,hijk⟩ := ha
  let f := (constants X).comp Complex.ofRealHom
  have hi := (map_ne_zero_iff f f.injective).mpr hijk
  unfold area at hi
  simp only [map_sub, map_mul] at hi
  let _ : CharZero X.left.functionField := charZero_of_injective_ringHom (constants X).injective
  refine lift_unique (i := i) (j := j) (k := k) ?_ h g
  exact hi

end Geometry017
end
