import Sole017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem cubic_equation {p : Pt} {x y : K} (sx : Sole p 2 x) (sy : Sole p 3 y)
    (no : ¬ HasSimplePole C) :
    ∃ a b c d e f : ℂ, a ≠ 0 ∧
    y^2 = constants C a*x^3 + constants C b*(x*y) + constants C c*x^2 +
      constants C d*y + constants C e*x + constants C f := by
  have hy : Sole p 6 (y^2) := sy.pow 2
  have hx : Sole p 6 (x^3) := sx.pow 3
  obtain ⟨a,h5,m5⟩ := lower_pole (n := 5) hy.away (fun _ => hy.ord.ge) hx
  have na : a ≠ 0 := by
    intro z
    rw [z,zero_smul,sub_zero] at m5
    have := m5 hy.nz
    have := hy.ord
    omega
  obtain ⟨b,h4,m4⟩ := lower_pole (n := 4) h5 m5 (sx.mul sy)
  obtain ⟨c,h3,m3⟩ := lower_pole (n := 3) h4 m4 (sx.pow 2)
  obtain ⟨d,h2,m2⟩ := lower_pole (n := 2) h3 m3 sy
  obtain ⟨e,h1,m1⟩ := lower_pole (n := 1) h2 m2 sx
  obtain ⟨f,hf⟩ := away_constant no h1 m1
  refine ⟨a,b,c,d,e,f,na,?_⟩
  change constants C f = y^2 - constants C a*x^3 - constants C b*(x*y) -
    constants C c*x^2 - constants C d*y - constants C e*x at hf
  linear_combination -hf
end Geometry017.Direct
