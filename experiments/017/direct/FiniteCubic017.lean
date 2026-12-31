import Value017
import Uniform017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma chart_preserves (p : Pt) {x y Q t : K} {a : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (mx : (valAt p).atLeast x 0) (my : (valAt p).atLeast y 0)
    (vq : Value p Q a) (na : a ≠ 0) (mt : (valAt p).atLeast t 1)
    (sx : StepAt (planeRing x y) Q t x) (sy : StepAt (planeRing x y) Q t y)
    (D : Derivation ℂ K K) (dt : (valAt p).atLeast (D t) 0) :
    ∀ f, inStalk C p f → inStalk C p (D f) := by
  obtain ⟨nq,oq⟩ := vq.unit na
  obtain ⟨nt,ot⟩ := plane_parameter p gen mx my nq oq mt sx sy
  apply (regular_iff p D t nt (by rw [ot];decide)).mpr
  rwa [ot,sub_self]

def SmoothCubic (a b : ℂ) : Prop :=
  ∀ c : ℂ, c^3+a*c+b = 0 → 3*c^2+a ≠ 0

set_option maxHeartbeats 800000 in
theorem finite_cubic (p : Pt) {x y : K} {a b : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (eq : y^2 = x^3+constants C a*x+constants C b) (sm : SmoothCubic a b)
    (mx : (valAt p).atLeast x 0) (my : (valAt p).atLeast y 0)
    (D : Derivation ℂ K K) (dx : (valAt p).atLeast (D x) 0) (dy : (valAt p).atLeast (D y) 0) :
    ∀ f, inStalk C p f → inStalk C p (D f) := by
  obtain ⟨c,hc⟩ := value_of_regular p mx
  obtain ⟨d,hd⟩ := value_of_regular p my
  have k := ((hc.pow 3).add ((value_scalar p a).mul hc)).add (value_scalar p b)
  rw [← eq] at k
  have e := (hd.pow 2).unique k
  have e' := congrArg (constants C) e
  simp only [map_pow,map_add,map_mul] at e'
  let P := x^2+x*constants C c+(constants C c)^2+constants C a
  let Q := y+constants C d
  have relation : Q*(y-constants C d) = (x-constants C c)*P := by
    unfold Q P
    linear_combination eq - e'
  let A := planeRing x y
  have ux : x ∈ A := Algebra.subset_adjoin (by simp : x ∈ ({x,y} : Set K))
  have uy : y ∈ A := Algebra.subset_adjoin (by simp : y ∈ ({x,y} : Set K))
  have ca (z : ℂ) : constants C z ∈ A := A.algebraMap_mem z
  have mp : P ∈ A := A.add_mem (A.add_mem (A.add_mem (A.pow_mem ux 2)
    (A.mul_mem ux (ca c))) (A.pow_mem (ca c) 2)) (ca a)
  have mq : Q ∈ A := A.add_mem uy (ca d)
  by_cases z : d = 0
  · have v : Value p P (3*c^2+a) := by
      have v := (((hc.pow 2).add (hc.mul (value_scalar p c))).add
        ((value_scalar p c).pow 2)).add (value_scalar p a)
      rwa [show c^2+c*c+c^2+a = 3*c^2+a by ring] at v
    have n := sm c (by simpa [z] using e.symm)
    have t : (valAt p).atLeast (D (y-constants C d)) 0 := by
      rw [map_sub,show D (constants C d) = 0 from D.map_algebraMap d,sub_zero]
      exact dy
    refine chart_preserves p gen mx my v n hd.modP ?_ ?_ D t
    · exact ⟨c,Q,mq,by change P*(x-constants C c) = _;rw [mul_comm,← relation,mul_comm]⟩
    · exact ⟨d,P,mp,mul_comm _ _⟩
  · have v : Value p Q (d+d) := hd.add (value_scalar p d)
    have n : d+d ≠ 0 := by rw [← two_mul];exact mul_ne_zero two_ne_zero z
    have t : (valAt p).atLeast (D (x-constants C c)) 0 := by
      rw [map_sub,show D (constants C c) = 0 from D.map_algebraMap c,sub_zero]
      exact dx
    exact chart_preserves p gen mx my v n hc.modP ⟨c,Q,mq,mul_comm _ _⟩
      ⟨d,P,mp,relation⟩ D t
end Geometry017.Direct
