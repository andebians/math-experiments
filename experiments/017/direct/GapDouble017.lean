import Double017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x : C.left.functionField}

lemma Away.obstruction_zero (h : Away p x) : obstructionMap p x = 0 := by
  rw [obstruction_kernel]
  refine ⟨x,fun q => ?_⟩
  by_cases e : q = p
  · subst q;simp [LocalOrder.atLeast]
  rw [atOne_away C p q e,zero_sub]
  intro k
  rw [LocalOrder.neg]
  exact h q e (neg_ne_zero.mp k)

theorem gap_of_orders (p : Pt) (h : ∀ n : ℕ, 2 ≤ n → ∃ y : K, Sole p n y) :
    gapRank p ≤ 1 := by
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  let L := obstructionMap p
  have o : (valAt p).o t⁻¹ = -1 := by rw [LocalOrder.invO _ nt,ot]
  have aux (n : ℕ) (f : K) (m : (valAt p).atLeast f (-(n:ℤ))) :
      ∃ a : ℂ, a • L t⁻¹ = L f := by
    induction n generalizing f with
    | zero =>
      refine ⟨0,?_⟩
      rw [zero_smul]
      symm
      apply (obstruction_kernel p _).mpr
      refine ⟨0,fun q => ?_⟩
      by_cases e : q = p
      · subst q;simpa using m
      simp [atOne_away C p q e,LocalOrder.atLeast]
    | succ n ih =>
      by_cases e : n = 0
      · subst n
        obtain ⟨a,k⟩ := cancel_lead p (inv_ne_zero nt) (f := f) (by rw [o];exact m)
        rw [o,neg_add_cancel] at k
        obtain ⟨b,u⟩ := ih _ (by simpa using k : (valAt p).atLeast (f-a • t⁻¹) (-((0:ℕ):ℤ)))
        rw [map_sub,L.map_smul] at u
        exact ⟨b+a,by rw [add_smul,u,sub_add_cancel]⟩
      obtain ⟨y,sy⟩ := h (n+1) (by omega)
      obtain ⟨a,k⟩ := cancel_lead p sy.nz (f := f) (by rw [sy.ord];exact m)
      rw [sy.ord,show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at k
      obtain ⟨b,u⟩ := ih _ k
      have z : L y = 0 := sy.away.obstruction_zero
      rw [map_sub,L.map_smul,z,smul_zero,sub_zero] at u
      exact ⟨b,u⟩
  apply rank_le_one (R := ℂ) (⟨L t⁻¹,t⁻¹,rfl⟩ : LinearMap.range L)
  rintro ⟨w,f,rfl⟩
  obtain ⟨a,e⟩ := aux (poles f p) f (fun _ => by unfold poles;omega)
  exact ⟨a,Subtype.ext e⟩

theorem triple_of_double (g : genus C ≤ 1) (sx : Sole p 2 x) : ∃ y : K, Sole p 3 y := by
  obtain ⟨n,m,y,sy⟩ := first_odd sx
  have l := first_odd_le_three g sx sy m
  have := m.1
  rcases (show n = 1 ∨ n = 3 by omega) with rfl|rfl
  · exact ⟨_,sy.pow 3⟩
  exact ⟨_,sy⟩

theorem gap_iff_double (g : genus C ≤ 1) (p : Pt) :
    gapRank p ≤ 1 ↔ ∃ x : K, Sole p 2 x := by
  constructor
  · intro k
    by_cases h : HasSimplePole C
    · obtain ⟨y,t⟩ := simple_everywhere h p
      have s : Sole p 1 y := ⟨t.nz,t.ord,fun q e _ => t.away q e⟩
      exact ⟨_,s.pow 2⟩
    exact small_gap_poles p k h 2 le_rfl
  rintro ⟨x,sx⟩
  obtain ⟨y,sy⟩ := triple_of_double g sx
  apply gap_of_orders
  intro n hn
  obtain ⟨z,_,hz⟩ := all_orders sx sy n hn
  exact ⟨_,hz⟩

theorem vector_double (g : genus C ≤ 1) (sx : Sole p 2 x) : Nonempty (VectorField C) := by
  obtain ⟨_,sy⟩ := triple_of_double g sx
  exact vector_of_two_three sx sy

theorem axis_double {m : ℕ} (a : Fin m → ℝ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → K) (model : PresentsCurve C r) (z q : K)
    (eq : ∀ i, r i^2 = (z-constants C (a i))^2+q)
    (g : genus C ≤ 1) (sx : Sole p 2 x) : q = 0 := by
  obtain ⟨V⟩ := vector_double g sx
  exact curve_axis (curveDivisors C) V a hm ha r model z q eq
end Geometry017.Direct
