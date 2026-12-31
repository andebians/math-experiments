import BoundD017
import Raise017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem local_derivative_test (p : Pt) (D : Derivation ℂ K K) (f : K)
    (nf : f ≠ 0) (pos : 0 < (valAt p).o f) (b : ℤ)
    (df : (valAt p).atLeast (D f) ((valAt p).o f - 1 + b)) :
    ∀ g, (valAt p).atLeast g 0 → (valAt p).atLeast (D g) b := by
  let L := valAt p
  have res (g) (m : L.atLeast g 0) : ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1 :=
    actual_residue (smooth_dvr C) p g ((actual_mem (smooth_dvr C) p _).mpr m)
  have cn (n : ℕ) (hn : n ≠ 0) : L.o (n:K) = 0 := by
    simpa only [map_natCast] using scalar_value p (n:ℂ) (Nat.cast_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := derivative_bound p D
  have lift (n : ℕ) (le : k + n ≤ b) : ∀ g, L.atLeast g 0 → L.atLeast (D g) (k+n) := by
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      apply L.raise_bound res cn f nf pos _ _ (ih (by omega))
      intro h
      have y : L.o f - 1 + b ≤ L.o (D f) := df h
      omega
  intro g m n
  by_cases h : k ≤ b
  · have u := lift (b-k).toNat (by omega) g m n
    change b ≤ L.o (D g)
    omega
  exact (le_of_not_ge h).trans (hk g m n)

theorem regular_iff (p : Pt) (D : Derivation ℂ K K) (f : K)
    (nf : f ≠ 0) (pos : 0 < (valAt p).o f) :
    (∀ g, inStalk C p g → inStalk C p (D g)) ↔
    (valAt p).atLeast (D f) ((valAt p).o f - 1) := by
  simp only [actual_mem (smooth_dvr C)]
  constructor
  · intro h
    have e : (((valAt p).o f).toNat:ℤ) = (valAt p).o f := Int.toNat_of_nonneg pos.le
    have k := (valAt p).lose_one h ((valAt p).o f).toNat f (fun _ => e.le)
    rwa [e] at k
  intro h
  exact local_derivative_test p D f nf pos 0 (by simpa using h)
end Geometry017.Direct
