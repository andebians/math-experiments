import Nonzero017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- Remove one leading pole coefficient at a time away from p. -/
theorem partial_fractions (D : Derivation ℂ K K) (p : Pt)
    (gen : ∀ q : Pt, q ≠ p → ∀ n : ℕ, ∃ y : K, y ≠ 0 ∧ (valAt q).o y = -(n:ℤ) ∧
      (∀ r, r ≠ q → 0 ≤ (valAt r).o y) ∧ (valAt p).atLeast (D y) 0)
    (s : Finset Pt) (E : Pt → ℕ) (out : ∀ q ∉ s, E q = 0) (ep : E p = 0)
    (f : K) (hf : boundedBy E f) : (valAt p).atLeast (D f) 0 := by
  classical
  generalize hn : ∑ q ∈ s, E q = n
  induction n using Nat.strong_induction_on generalizing E f with
  | h n ih =>
    by_cases z : ∀ q, E q = 0
    · obtain ⟨c,rfl⟩ := constant_of_all_stalks f (fun q =>
        (actual_mem (smooth_dvr C) q _).mpr (by simpa [z] using hf q))
      change (valAt p).atLeast (D (algebraMap ℂ K c)) 0
      simp [D.map_algebraMap,LocalOrder.atLeast]
    push Not at z
    obtain ⟨q,hq⟩ := z
    have m : q ∈ s := Classical.byContradiction fun h => hq (out q h)
    have ne : q ≠ p := fun e => hq (e.symm ▸ ep)
    let F := fun r => E r - if r = q then 1 else 0
    have step : (∑ r ∈ s, F r) + 1 = n := by
      have eq : E = fun r => F r + (if r = q then 1 else 0) := by
        funext r
        by_cases e : r = q
        · subst r; simp [F,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]
        simp [F,e]
      conv at hn => lhs; arg 2; rw [eq]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos m] at hn
      exact hn
    obtain ⟨y,ny,oy,ay,dy⟩ := gen q ne (E q)
    obtain ⟨a,ha⟩ := cancel_lead q ny (f := f) (by rw [oy];exact hf q)
    have by' : boundedBy E y := by
      intro r _
      by_cases e : r = q
      · subst r; exact oy.ge
      have := ay r e
      omega
    have smaller : boundedBy F (f-a • y) := by
      intro r
      by_cases e : r = q
      · subst r
        intro k
        have v := ha k
        rw [oy] at v
        simp only [F,if_true]
        omega
      simpa [F,e] using bounded_sub hf by' a r
    have u := ih (∑ r ∈ s, F r) (by omega) F
      (fun r mr => by simp [F,out r mr]) (by simp [F,ep]) _ smaller rfl
    rw [map_sub,show D (a • y) = a • D y from D.toLinearMap.map_smul a y] at u
    have v := (valAt p).add u (scale_order p a dy)
    rwa [sub_add_cancel] at v
end Geometry017.Direct
