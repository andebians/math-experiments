import GapDouble017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- Forget one point in the dimension estimate, assuming every function
regular away from it is constant. -/
def exceptBound (v : Pt) (E : Pt → ℕ) (f : K) : Prop :=
  ∀ p, p ≠ v → (valAt p).atLeast f (-(E p:ℤ))

lemma except_sub {v : Pt} {E : Pt → ℕ} {f g : K} (h : exceptBound v E f)
    (k : exceptBound v E g) (a : ℂ) : exceptBound v E (f-a • g) := by
  intro p e
  rw [sub_eq_add_neg,← neg_smul]
  exact (valAt p).add (h p e) (scale_order p (-a) (k p e))

theorem except_span (v : Pt) (only : ∀ f : K, Away v f → ∃ c, constants C c = f)
    (s : Finset Pt) (vs : v ∉ s) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) :
    ∃ B : Finset K, B.card ≤ (∑ p ∈ s, E p) + 1 ∧
      ∀ f, exceptBound v E f → f ∈ Submodule.span ℂ (B : Set K) := by
  classical
  generalize hn : ∑ p ∈ s, E p = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases z : ∀ p, E p = 0
    · refine ⟨{1}, by simp, fun f hf => ?_⟩
      obtain ⟨c,rfl⟩ := only f (fun p np => by simpa [z] using hf p np)
      have m : (1:K) ∈ Submodule.span ℂ (({1} : Finset K) : Set K) :=
        Submodule.subset_span (by simp)
      have k := Submodule.smul_mem _ c m
      change constants C c * 1 ∈ _ at k
      rwa [mul_one] at k
    push Not at z
    obtain ⟨p,hp⟩ := z
    have mem : p ∈ s := Classical.byContradiction fun h => hp (out p h)
    have np : p ≠ v := fun e => vs (e ▸ mem)
    let F := fun q => E q - if q = p then 1 else 0
    have step : (∑ q ∈ s, F q) + 1 = n := by
      have eq : E = fun q => F q + (if q = p then 1 else 0) := by
        funext q
        by_cases e : q = p
        · subst q; simp [F,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
        simp [F,e]
      conv at hn => lhs; arg 2; rw [eq]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos mem] at hn
      exact hn
    obtain ⟨B,hB,b⟩ := ih _ (Nat.lt_of_succ_le step.le) F
      (fun q m => by simp [F,out q m]) rfl
    have smaller (f : K) (hf : exceptBound v E f)
        (u : (valAt p).atLeast f (-(E p:ℤ)+1)) : exceptBound v F f := by
      intro q nq
      by_cases e : q = p
      · subst q
        intro ne
        have := u ne
        simp only [F,if_true]
        omega
      simpa [F,e] using hf q nq
    by_cases ex : ∃ g : K, exceptBound v E g ∧ g ≠ 0 ∧ (valAt p).o g = -(E p:ℤ)
    · obtain ⟨g,hg,ng,og⟩ := ex
      refine ⟨insert g B, (Finset.card_insert_le _ _).trans (by omega), fun f hf => ?_⟩
      obtain ⟨a,r⟩ := cancel_lead p ng (f := f) (by rw [og]; exact hf p np)
      rw [og] at r
      let M := Submodule.span ℂ ((insert g B : Finset K) : Set K)
      have m : f-a • g ∈ M := (Submodule.span_mono (show (B : Set K) ⊆
          ((insert g B : Finset K) : Set K) from fun x hx => Finset.mem_insert_of_mem hx))
          (b _ (smaller _ (except_sub hf hg a) r))
      have k : g ∈ M := Submodule.subset_span (by simp)
      change f ∈ M
      simpa using M.add_mem m (M.smul_mem a k)
    refine ⟨B,by omega,fun f hf => b _ (smaller f hf ?_)⟩
    intro ne
    have a := hf p np ne
    have t : (valAt p).o f ≠ -(E p:ℤ) := fun e => ex ⟨f,hf,ne,e⟩
    omega

theorem except_count (v : Pt) (only : ∀ f : K, Away v f → ∃ c, constants C c = f) {ι : Type} [Fintype ι] (b : ι → K) (li : LinearIndependent ℂ b)
    (s : Finset Pt) (vs : v ∉ s) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) (ok : ∀ i, exceptBound v E (b i)) :
    Fintype.card ι ≤ (∑ p ∈ s, E p) + 1 := by
  classical
  obtain ⟨B,hB,m⟩ := except_span v only s vs E out
  let M := Submodule.span ℂ (B : Set K)
  let v : ι → M := fun i => ⟨b i,m _ (ok i)⟩
  have hl : LinearIndependent ℂ v := LinearIndependent.of_comp M.subtype li
  have le : Module.finrank ℂ M ≤ B.card := by
    simpa using (finrank_span_le_card (R := ℂ) (B : Set K))
  exact hl.fintype_card_le_finrank.trans (le.trans hB)
end Geometry017.Direct
