import Duality017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem simple_everywhere (h : HasSimplePole C) (p : Pt) : ∃ x : K, SimplePole x p := by
  obtain ⟨x,q,hx⟩ := h
  by_cases e : p = q
  · exact ⟨x,e.symm ▸ hx⟩
  have m := (actual_mem (smooth_dvr C) p x).mpr (fun _ => hx.away p e)
  obtain ⟨a,ha⟩ := actual_residue (smooth_dvr C) p x m
  have k := hx.shift a
  exact ⟨_,k.flip (q := p) (ha k.nz)⟩

lemma single_support_zero {ell : Pt → K →ₗ[ℂ] ℂ} (r : ResidueRelations C ell)
    (p : Pt) (x : K) (m : ∀ q, q ≠ p → inStalk C q x) : ell p x = 0 := by
  classical
  have h := balanced_sum C ell r {p} x (fun q h => m q (by simpa using h))
  simpa using h

theorem no_obstruction_at {ell : Pt → K →ₗ[ℂ] ℂ} (r : ResidueRelations C ell)
    {p : Pt} {y : K} (h : SimplePole y p) (f : K) : ell p f = 0 := by
  suffices ∀ n : ℕ, ∀ x : K, (valAt p).atLeast x (-(n:ℤ)) → ell p x = 0 from
    this (poles f p) f (fun _ => by unfold poles;omega)
  intro n
  induction n with
  | zero =>
    intro x m
    exact r.1 p x ((actual_mem (smooth_dvr C) p x).mpr (by simpa using m))
  | succ n ih =>
    intro x m
    have oy : (valAt p).o (y^(n+1)) = -((n+1:ℕ):ℤ) := by
      rw [ord_power h.nz,h.ord,mul_neg_one]
    obtain ⟨a,ha⟩ := cancel_lead p (pow_ne_zero (n+1) h.nz) (f := x) (by rw [oy];exact m)
    have z : ell p (y^(n+1)) = 0 := by
      apply single_support_zero r
      intro q ne
      apply (actual_mem (smooth_dvr C) q _).mpr
      intro _
      change 0 ≤ (valAt q).o (y^(n+1))
      rw [ord_power h.nz]
      exact mul_nonneg (by positivity) (h.away q ne)
    rw [oy,show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at ha
    have u := ih _ ha
    rwa [map_sub,map_smul,z,smul_zero,sub_zero] at u

theorem no_obstruction_iff :
    HasSimplePole C ↔ ∀ ell, ResidueRelations C ell → ell = 0 := by
  constructor
  · intro h ell r
    funext p
    obtain ⟨x,hx⟩ := simple_everywhere h p
    exact LinearMap.ext (no_obstruction_at r hx)
  intro h
  obtain ⟨p⟩ := (curveDivisors C).nonempty
  by_contra n
  obtain ⟨ell,u,b,_,_,det⟩ := obstruction_at C p (fun ⟨x,t⟩ => n ⟨x,p,t⟩)
  exact det (by rw [h ell b];rfl)

theorem representation_simple (h : HasSimplePole C) : ResidueRepresentation C := by
  intro ell r
  rw [no_obstruction_iff.mp h ell r]
  exact ⟨0,fun p => ⟨0,fun _ _ _ _ => rfl,fun _ => rfl⟩⟩

theorem interpolate_simple (h : HasSimplePole C) (s : Finset Pt) (v : Pt → K) :
    (∑ p ∈ s, atOne C p (v p)) ∈ solvable C := by
  rw [interpolation_iff]
  intro ell r
  simp [no_obstruction_iff.mp h ell r]
end Geometry017.Direct
