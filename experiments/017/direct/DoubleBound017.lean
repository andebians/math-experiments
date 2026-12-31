import Dimension017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem double_iff_dimension (p : Pt) :
    (∃ x : K, Sole p 2 x) ↔ 2 ≤ Module.finrank ℂ (poleSpace p 2) := by
  classical
  obtain ⟨b⟩ := pole_basis p 2
  rw [Module.finrank_eq_card_basis b,Fintype.card_coe]
  constructor
  · rintro ⟨x,h⟩
    have z : Sole p 0 (1:K) := ⟨one_ne_zero,by simp [LocalOrder.one],
      fun q _ _ => (valAt q).one.ge⟩
    have m : 0 ∈ realized p 2 := Finset.mem_filter.mpr
      ⟨by simp,fun g => g ⟨_,z⟩⟩
    have n : 2 ∈ realized p 2 := Finset.mem_filter.mpr
      ⟨by simp,fun g => g ⟨_,h⟩⟩
    have sub : ({0,2} : Finset ℕ) ⊆ realized p 2 :=
      Finset.insert_subset m (Finset.singleton_subset_iff.mpr n)
    simpa using Finset.card_le_card sub
  intro h
  by_contra no
  have sub : realized p 2 ⊆ ({0} : Finset ℕ) := by
    intro i hi
    obtain ⟨f,k⟩ := realized_exists p 2 ⟨i,hi⟩
    have e : Sole p i f.val := k
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mem_singleton]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rfl
    · exact (no ⟨_,e.pow 2⟩).elim
    exact (no ⟨_,e⟩).elim
  have a := Finset.card_le_card sub
  rw [Finset.card_singleton] at a
  omega

theorem gap_iff_dimension (g : genus C ≤ 1) (p : Pt) :
    gapRank p ≤ 1 ↔ 2 ≤ Module.finrank ℂ (poleSpace p 2) :=
  (gap_iff_double g p).trans (double_iff_dimension p)

def DoublePoleGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → ∃ p : ClosedPt X, 2 ≤ Module.finrank ℂ (poleSpace p 2)

theorem double_goal_iff_gap : DoublePoleGoal ↔ GapGoal := by
  constructor
  · intro h X i pr sm g
    obtain ⟨p,k⟩ := h X g
    exact ⟨p,(gap_iff_dimension g p).mpr k⟩
  intro h X i pr sm g
  obtain ⟨p,k⟩ := h X g
  exact ⟨p,(gap_iff_dimension g p).mp k⟩

theorem axis_of_double_goal (h : DoublePoleGoal) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_of_gap (double_goal_iff_gap.mp h)
theorem graph_double {p : Pt} {x : K} (g : genus C ≤ 1) (sx : Sole p 2 x)
    {m : ℕ} (hm : 8 ≤ m) (a b : Fin m → ℂ) (ia : Function.Injective a)
    (ib : Function.Injective b) (r : Fin m → K) (model : PresentsCurve C r)
    (z w : K) (eq : ∀ i, r i^2 = (z-constants C (a i))*(w-constants C (b i))) :
    (∀ c, z ≠ constants C c) ∧ (∀ c, w ≠ constants C c) := by
  obtain ⟨V⟩ := vector_double g sx
  obtain ⟨l,u⟩ := graph_from_vector V hm a b ia ib r model z w eq
  constructor
  · intro c e;apply l;rw [e];exact V.D.map_algebraMap c
  · intro c e;apply u;rw [e];exact V.D.map_algebraMap c
end Geometry017.Direct
