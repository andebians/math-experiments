import FiniteCubic017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem cubic_charts (p : Pt) {x y : K} {a b : ℂ}
    (eq : y^2 = x^3+constants C a*x+constants C b) (ny : y ≠ 0) :
    ((valAt p).atLeast x 0 ∧ (valAt p).atLeast y 0) ∨
    (Value p (x/y) 0 ∧ Value p y⁻¹ 0) := by
  by_cases h : (valAt p).atLeast x 0
  · obtain ⟨c,v⟩ := value_of_regular p h
    have z := (((v.pow 3).add ((value_scalar p a).mul v)).add (value_scalar p b)).reg
    rw [← eq,pow_two] at z
    have k := z (mul_ne_zero ny ny)
    rw [LocalOrder.product _ ny ny] at k
    exact .inl ⟨h,fun _ => by omega⟩
  unfold LocalOrder.atLeast at h
  push Not at h
  obtain ⟨nx,ox⟩ := h
  have lt : (valAt p).o y < (valAt p).o x := by
    by_contra! ge
    have vi : Value p x⁻¹ 0 := value_zero (fun _ => by rw [LocalOrder.invO _ nx];omega)
    obtain ⟨c,vc⟩ := value_of_regular p (x := y/x)
      (fun _ => by rw [LocalOrder.divO _ ny nx];omega)
    have w := ((((vc.pow 2).mul vi).sub ((value_scalar p a).mul (vi.pow 2))).sub
      ((value_scalar p b).mul (vi.pow 3)))
    have z : (y/x)^2*x⁻¹-constants C a*(x⁻¹)^2-constants C b*(x⁻¹)^3 = 1 := by
      field_simp
      linear_combination eq
    rw [z] at w
    have one : Value p 1 1 := by simpa using value_scalar p 1
    have bad := w.unique one
    norm_num at bad
  exact .inr ⟨value_zero (fun _ => by rw [LocalOrder.divO _ nx ny];omega),
    value_zero (fun _ => by rw [LocalOrder.invO _ ny];omega)⟩

lemma infinity_adjoin {F : Type} [Field F] [Algebra ℂ F] {x y : F} (ny : y ≠ 0)
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set F) = ⊤) :
    IntermediateField.adjoin ℂ ({x/y,y⁻¹} : Set F) = ⊤ := by
  let E := IntermediateField.adjoin ℂ ({x/y,y⁻¹} : Set F)
  have u : x/y ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have v : y⁻¹ ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have b : y ∈ E := by simpa using E.inv_mem v
  have a : x ∈ E := by simpa [ny] using E.mul_mem u b
  apply top_unique
  rw [← gen,IntermediateField.adjoin_le_iff]
  intro z m
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl
  · exact a
  · exact b

theorem infinity_cubic (p : Pt) {x y : K} {a b : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (eq : y^2 = x^3+constants C a*x+constants C b) (ny : y ≠ 0)
    (hu : Value p (x/y) 0) (hv : Value p y⁻¹ 0)
    (D : Derivation ℂ K K) (du : (valAt p).atLeast (D (x/y)) 0) :
    ∀ f, inStalk C p f → inStalk C p (D f) := by
  let u := x/y
  let v := y⁻¹
  let Q := 1-constants C a*u*v-constants C b*v^2
  have one : Value p 1 1 := by simpa using value_scalar p 1
  have vq : Value p Q 1 := by
    simpa only [Q,u,v,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using
      (one.sub (((value_scalar p a).mul hu).mul hv)).sub ((value_scalar p b).mul (hv.pow 2))
  let A := planeRing u v
  have mu : u ∈ A := Algebra.subset_adjoin (by simp : u ∈ ({u,v} : Set K))
  have mv : v ∈ A := Algebra.subset_adjoin (by simp : v ∈ ({u,v} : Set K))
  have ca (z : ℂ) : constants C z ∈ A := A.algebraMap_mem z
  have mq : Q ∈ A := A.sub_mem (A.sub_mem A.one_mem (A.mul_mem (A.mul_mem (ca a) mu) mv))
    (A.mul_mem (ca b) (A.pow_mem mv 2))
  have rel : Q*v = u*u^2 := by
    unfold Q u v
    field_simp
    linear_combination eq
  have pos : (valAt p).atLeast u 1 := by simpa [u] using hu.modP
  refine chart_preserves p (infinity_adjoin ny gen) hu.reg hv.reg vq one_ne_zero pos ?_ ?_ D du
  · exact ⟨0,Q,mq,by rw [map_zero,sub_zero,mul_comm]⟩
  · exact ⟨0,u^2,A.pow_mem mu 2,by rw [map_zero,sub_zero];exact rel⟩
end Geometry017.Direct
