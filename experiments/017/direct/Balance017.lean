import PrincipalParts017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def ResidueRelations (ell : Pt → K →ₗ[ℂ] ℂ) : Prop :=
  (∀ p f, inStalk C p f → ell p f = 0) ∧
  ∀ f : K, ∑ p ∈ (principalOnCurve C f).support, ell p f = 0

open Classical in
omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma supported_sum (s : Finset Pt) (v : Pt → K) (p : Pt) :
    (∑ q ∈ s, atOne C q (v q)) p = if p ∈ s then v p else 0 := by
  classical
  rw [Finset.sum_apply]
  simp [atOne]

theorem obstruction_balanced (L : (Pt → K) →ₗ[ℂ] ℂ) (h : Obstruction C L) :
    ResidueRelations C (fun p => L.comp (atOne C p)) := by
  classical
  constructor
  · intro p f m
    apply h
    refine ⟨0,fun q => ?_⟩
    rw [sub_zero]
    by_cases e : q = p
    · subst q;rw [atOne_here];exact (actual_mem (smooth_dvr C) p _).mp m
    rw [atOne_away C p q e]
    simp [LocalOrder.atLeast]
  intro f
  simp only [LinearMap.comp_apply,← map_sum]
  apply h
  refine ⟨f,fun p => ?_⟩
  rw [supported_sum C _ (fun _ => f)]
  split
  · simp [LocalOrder.atLeast]
  rename_i m
  rw [zero_sub]
  intro _
  rw [LocalOrder.neg,outside_order m]

theorem balanced_sum (ell : Pt → K →ₗ[ℂ] ℂ) (h : ResidueRelations C ell) (s : Finset Pt)
    (f : K) (outside : ∀ p ∉ s, inStalk C p f) : ∑ p ∈ s, ell p f = 0 := by
  classical
  let T := (principalOnCurve C f).support
  calc
    _ = ∑ p ∈ s ∪ T, ell p f := Finset.sum_subset Finset.subset_union_left
      (fun p _ m => h.1 _ _ (outside p m))
    _ = ∑ p ∈ T, ell p f := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ m
      apply h.1
      apply (actual_mem (smooth_dvr C) p _).mpr
      intro _
      change 0 ≤ (valAt p).o f
      rw [outside_order m]
    _ = 0 := h.2 f

/-- Finite interpolation criterion, before identifying the dual with differentials. -/
theorem interpolation_iff (s : Finset Pt) (v : Pt → K) :
    (∑ p ∈ s, atOne C p (v p)) ∈ solvable C ↔
    ∀ ell, ResidueRelations C ell → ∑ p ∈ s, ell p (v p) = 0 := by
  classical
  constructor
  · rintro ⟨f,hf⟩ ell h
    have m (p : Pt) := hf p
    simp only [supported_sum] at m
    have out (p) (hp : p ∉ s) : inStalk C p f := by
      apply (actual_mem (smooth_dvr C) p _).mpr
      intro nf
      have k := m p
      rw [if_neg hp,zero_sub] at k
      simpa only [LocalOrder.neg] using k (neg_ne_zero.mpr nf)
    rw [← balanced_sum C ell h s f out]
    apply Finset.sum_congr rfl
    intro p hp
    have k := m p
    rw [if_pos hp] at k
    have t := h.1 p _ ((actual_mem (smooth_dvr C) p _).mpr k)
    rwa [map_sub,sub_eq_zero] at t
  intro h
  by_contra n
  obtain ⟨L,b,u⟩ := (obstruction_iff C _).mp n
  apply u
  rw [map_sum]
  exact h _ (obstruction_balanced C L b)
end Geometry017.Direct
