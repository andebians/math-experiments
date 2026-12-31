-- Adapted from constantterm/gln, Challenge.lean 29401–29439, Apache-2.0.
-- Isolated namespace and imports for Lean v4.33.1. No proof objects from gln.
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Geometrically.Connected
set_option autoImplicit false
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

