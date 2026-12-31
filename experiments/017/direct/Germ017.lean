import Cotangent017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

def intoField (U : C.left.Opens) [Nonempty U] : Fn C U →ₐ[ℂ] K :=
  { (C.left.germToFunctionField U).hom with
    commutes' := scalar_generic C U }

local instance gAlg (U : C.left.Opens) [Nonempty U] : Algebra (Fn C U) K :=
  (intoField C U).toAlgebra
local instance gTower (U : C.left.Opens) [Nonempty U] : IsScalarTower ℂ (Fn C U) K :=
  IsScalarTower.of_algHom (intoField C U)

def atGeneric (U : C.left.Opens) [Nonempty U] : Ω[Fn C U⁄ℂ] →ₗ[Fn C U] Ω[K⁄ℂ] :=
  KaehlerDifferential.map ℂ ℂ (Fn C U) K

lemma atGeneric_d (U : C.left.Opens) [Nonempty U] (f : Fn C U) :
    atGeneric C U (KaehlerDifferential.D ℂ (Fn C U) f) =
      KaehlerDifferential.D ℂ K (intoField C U f) :=
  KaehlerDifferential.map_D ℂ ℂ (Fn C U) K f

lemma atGeneric_mul (U : C.left.Opens) [Nonempty U] (a : Fn C U) (x : Ω[Fn C U⁄ℂ]) :
    atGeneric C U (a • x) = intoField C U a • atGeneric C U x := by
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul K a _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma generic_res {U V : C.left.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (a : Fn C U) : intoField C V (res C h a) = intoField C U a :=
  C.left.presheaf.germ_res_apply (homOfLE h) (genericPoint C.left) _ a

omit [IsIntegral C.left] in
lemma res_d {U V : C.left.Opens} (h : V ≤ U) (a : Fn C U) :
    resForm C h (KaehlerDifferential.D ℂ (Fn C U) a) =
      KaehlerDifferential.D ℂ (Fn C V) (res C h a) := by
  let _ := (res C h).toAlgebra
  have : IsScalarTower ℂ (Fn C U) (Fn C V) := .of_algHom (res C h)
  exact KaehlerDifferential.map_D ℂ ℂ (Fn C U) (Fn C V) a

omit [IsIntegral C.left] in
lemma res_mul {U V : C.left.Opens} (h : V ≤ U) (a : Fn C U) (x : Ω[Fn C U⁄ℂ]) :
    resForm C h (a • x) = res C h a • resForm C h x := by
  let _ := (res C h).toAlgebra
  have : IsScalarTower ℂ (Fn C U) (Fn C V) := .of_algHom (res C h)
  change KaehlerDifferential.map ℂ ℂ (Fn C U) (Fn C V) (a • x) = _
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul (Fn C V) a (resForm C h x)).symm

theorem atGeneric_res {U V : C.left.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (x : Ω[Fn C U⁄ℂ]) : atGeneric C V (resForm C h x) = atGeneric C U x := by
  have m : x ∈ Submodule.span (Fn C U) (Set.range (KaehlerDifferential.D ℂ (Fn C U))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction m using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    rw [res_d,atGeneric_d,atGeneric_d,generic_res]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul a y _ ih => rw [res_mul,atGeneric_mul,atGeneric_mul,generic_res,ih]
end Geometry017.Direct
