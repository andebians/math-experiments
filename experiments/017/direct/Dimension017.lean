import GapBasis017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def poleSpace (p : Pt) (n : ℕ) : Submodule ℂ K where
  carrier := {f | Away p f ∧ (valAt p).atLeast f (-(n:ℤ))}
  zero_mem' := ⟨fun _ _ => by simp [LocalOrder.atLeast],by simp [LocalOrder.atLeast]⟩
  add_mem' := by
    rintro f g ⟨h,a⟩ ⟨k,b⟩
    exact ⟨fun q e => (valAt q).add (h q e) (k q e),(valAt p).add a b⟩
  smul_mem' := by
    rintro c f ⟨h,a⟩
    exact ⟨fun q e => scale_order q c (h q e),scale_order p c a⟩

open Classical in
def realized (p : Pt) (n : ℕ) := (Finset.range (n+1)).filter (fun i => i ∉ PoleGaps p)
open Classical in
def missing (p : Pt) (n : ℕ) := (Finset.range (n+1)).filter (fun i => i ∈ PoleGaps p)

lemma realized_exists (p : Pt) (n : ℕ) (i : realized p n) :
    ∃ x : poleSpace p n, Sole p i.val x.val := by
  classical
  obtain ⟨l,k⟩ := Finset.mem_filter.mp i.property
  obtain ⟨x,h⟩ := (Classical.byContradiction (fun t => k t) : ∃ x : K, Sole p i.val x)
  have := Finset.mem_range.mp l
  exact ⟨⟨x,h.away,fun _ => by rw [h.ord];omega⟩,h⟩

lemma nonpositive_away (p : Pt) (f : K) (nf : f ≠ 0) (h : Away p f) :
    (valAt p).o f ≤ 0 := by
  by_contra! pos
  obtain ⟨c,e⟩ := constant_of_all_stalks f (fun q => by
    apply (actual_mem (smooth_dvr C) q _).mpr
    by_cases k : q = p
    · subst q;exact fun _ => pos.le
    exact h q k)
  have a := scalar_positive p c (by rw [e];exact fun _ => pos)
  exact nf (by rw [← e,a,map_zero])

theorem pole_basis (p : Pt) (n : ℕ) :
    Nonempty (Module.Basis (realized p n) ℂ (poleSpace p n)) := by
  classical
  choose b hb using realized_exists p n
  have li : LinearIndependent ℂ b := by
    apply LinearIndependent.of_comp (poleSpace p n).subtype
    apply independent_by_order (C := C) _ (fun i => (hb i).nz)
    intro S h
    obtain ⟨i,m,l⟩ := Finset.exists_max_image S (fun j => j.val) h
    refine ⟨p,i,m,?_⟩
    intro j mj ne
    rw [(hb i).ord,(hb j).ord]
    have := l j mj
    have k : j.val ≠ i.val := fun e => ne (Subtype.ext e)
    omega
  let W := Submodule.span ℂ (Set.range b)
  have all (k : ℕ) (f : poleSpace p n) (eq : poles f.val p = k) : f ∈ W := by
    induction k using Nat.strong_induction_on generalizing f with
    | h k ih =>
      by_cases z : f.val = 0
      · rw [show f = 0 from Subtype.ext z];exact W.zero_mem
      have hf := f.property.1
      have le := f.property.2 z
      have v := nonpositive_away p f.val z hf
      unfold poles at eq
      have ord : (valAt p).o f.val = -(k:ℤ) := by omega
      have g : k ∈ realized p n := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),fun t => t ⟨f.val,z,ord,hf⟩⟩
      let i : realized p n := ⟨k,g⟩
      have s : Sole p k (b i).val := hb i
      obtain ⟨c,t⟩ := cancel_lead p s.nz (f := f.val) (fun _ => by rw [s.ord,ord])
      rw [s.ord] at t
      let r := f-c • b i
      have mr : r ∈ W := by
        by_cases a : r.val = 0
        · rw [show r = 0 from Subtype.ext a];exact W.zero_mem
        have e : -(k:ℤ)+1 ≤ (valAt p).o r.val := t a
        have u := nonpositive_away p _ a r.property.1
        exact ih (poles r.val p) (by unfold poles;omega) r rfl
      have w : b i ∈ W := Submodule.subset_span ⟨i,rfl⟩
      simpa [r] using W.add_mem mr (W.smul_mem c w)
  exact ⟨Module.Basis.mk li (fun f _ => all _ f rfl)⟩

theorem pole_dimension (p : Pt) (n : ℕ) :
    Module.finrank ℂ (poleSpace p n) + (missing p n).card = n+1 := by
  classical
  obtain ⟨b⟩ := pole_basis p n
  rw [Module.finrank_eq_card_basis b,Fintype.card_coe,add_comm]
  unfold missing realized
  rw [Finset.card_filter_add_card_filter_not,Finset.card_range]

theorem eventual_dimension (p : Pt) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Module.finrank ℂ (poleSpace p n) + Nat.card (PoleGaps p) = n+1 := by
  classical
  obtain ⟨N,u⟩ := eventual_poles p
  refine ⟨N,fun n h => ?_⟩
  have e : missing p n = (finite_gaps p).toFinset := by
    ext i
    simp only [missing,Finset.mem_filter,Finset.mem_range,Set.Finite.mem_toFinset]
    exact ⟨And.right,fun m => ⟨by by_contra! k;exact m (u i (by omega)),m⟩⟩
  let _ := (finite_gaps p).fintype
  rw [Nat.card_eq_fintype_card]
  have t := pole_dimension p n
  rw [e,Set.Finite.card_toFinset] at t
  exact t
end Geometry017.Direct
