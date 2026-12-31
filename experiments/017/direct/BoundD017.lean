import Chart017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

set_option backward.isDefEq.respectTransparency.types false in
lemma derivative_bound (p : Pt) (D : Derivation ℂ K K) :
    ∃ k : ℤ, ∀ f : K, (valAt p).atLeast f 0 → (valAt p).atLeast (D f) k := by
  let L := valAt p
  obtain ⟨U,hU,m,b,hb⟩ := smooth_chart C p
  have : Nonempty U := ⟨⟨p.val,m⟩⟩
  let v : K := D.liftKaehlerDifferential (atGeneric C U b)
  let k := L.o v
  have bd (a : Fn C U) : L.atLeast (D (intoField C U a)) k := by
    obtain ⟨c,hc⟩ := hb (KaehlerDifferential.D ℂ (Fn C U) a)
    have cm : inStalk C p (intoField C U c) :=
      ⟨C.left.presheaf.germ U p.val m c,
        C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) c⟩
    have ca : L.atLeast (intoField C U c) 0 := (actual_mem (smooth_dvr C) p _).mp cm
    rw [← D.liftKaehlerDifferential_comp_D,← atGeneric_d,← hc,atGeneric_mul,
      D.liftKaehlerDifferential.map_smul,smul_eq_mul]
    simpa only [zero_add] using L.mul ca (show L.atLeast v k from fun _ => le_rfl)
  refine ⟨k,?_⟩
  intro f hf
  obtain ⟨a,b',e,n,h⟩ := fraction_at C p U hU m f ((actual_mem (smooth_dvr C) p _).mpr hf)
  have ib := (actual_mem (smooth_dvr C) p _).mp h
  have fd : D f = (intoField C U b')⁻¹ *
      (D (intoField C U a) + -(f * D (intoField C U b'))) := by
    have y := congrArg D e
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at y
    apply mul_left_cancel₀ n
    rw [mul_inv_cancel_left₀ n]
    linear_combination y
  rw [fd]
  have neg : L.atLeast (-(f * D (intoField C U b'))) k := by
    intro nz
    rw [L.neg]
    simpa only [zero_add] using L.mul hf (bd b') (neg_ne_zero.mp nz)
  simpa only [zero_add] using L.mul ib (L.add (bd a) neg)
end Geometry017.Direct
