import PlaneChart017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem plane_parameter (p : Pt) {x y Q t : K}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (mx : (valAt p).atLeast x 0) (my : (valAt p).atLeast y 0)
    (nq : Q ≠ 0) (oq : (valAt p).o Q = 0) (mt : (valAt p).atLeast t 1)
    (sx : StepAt (planeRing x y) Q t x) (sy : StepAt (planeRing x y) Q t y) :
    t ≠ 0 ∧ (valAt p).o t = 1 := by
  let L := valAt p
  have step (z : K) (m : z ∈ planeRing x y) (nz : z ≠ 0) (pos : 0 < L.o z) :
      ∃ r ∈ planeRing x y, r ≠ 0 ∧ t ≠ 0 ∧ L.o z = L.o t + L.o r := by
    obtain ⟨c,r,mr,e⟩ := polynomial_step sx sy m
    change Q*(z-constants C c) = t*r at e
    have a : L.atLeast (z-constants C c) 1 := by
      intro n
      have u : t*r ≠ 0 := e ▸ mul_ne_zero nq n
      have v := L.mul mt (plane_regular p mx my mr) u
      rw [← e,L.product nq n,show L.o Q = 0 from oq] at v
      omega
    have b := positive_sub p (show L.atLeast z 1 from fun _ => pos) a
    rw [sub_sub_cancel] at b
    have eq := scalar_positive p c b
    rw [eq,map_zero,sub_zero] at e
    have u : t*r ≠ 0 := e ▸ mul_ne_zero nq nz
    obtain ⟨nt,nr⟩ := mul_ne_zero_iff.mp u
    have v := L.product nq nz
    rw [e,L.product nt nr,show L.o Q = 0 from oq] at v
    exact ⟨r,mr,nr,nt,by omega⟩
  have mult (z : K) (m : z ∈ planeRing x y) (nz : z ≠ 0) : L.o t ∣ L.o z := by
    generalize hn : (L.o z).toNat = n
    induction n using Nat.strong_induction_on generalizing z with
    | h n ih =>
      have nn : 0 ≤ L.o z := plane_regular p mx my m nz
      by_cases e : L.o z = 0
      · rw [e];exact dvd_zero _
      obtain ⟨r,mr,nr,nt,eq⟩ := step z m nz (by omega)
      have u : 1 ≤ L.o t := mt nt
      rw [eq]
      exact dvd_add (dvd_refl _) (ih (L.o r).toNat (by omega) r mr nr rfl)
  obtain ⟨w,nw,ow⟩ := L.param
  have mw : w ∈ IntermediateField.adjoin ℂ ({x,y} : Set K) := by rw [gen];trivial
  obtain ⟨r,mr,s,ms,e⟩ := IntermediateField.mem_adjoin_iff_div.mp mw
  have nr : r ≠ 0 := fun z => nw (by rw [e,z,zero_div])
  have ns : s ≠ 0 := fun z => nw (by rw [e,z,div_zero])
  rw [e,L.divO nr ns] at ow
  have nn : 0 ≤ L.o s := plane_regular p mx my ms ns
  obtain ⟨_,_,_,nt,_⟩ := step r mr nr (by omega)
  have v := dvd_sub (mult r mr nr) (mult s ms ns)
  rw [ow] at v
  have h := Int.le_of_dvd (show (0:ℤ) < 1 by decide) v
  exact ⟨nt,le_antisymm h (mt nt)⟩
end Geometry017.Direct
