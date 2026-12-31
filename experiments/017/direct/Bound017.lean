import Fibres017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

abbrev valAt (p : Pt) := actualOrder (smooth_dvr C) p

lemma scale_order (p : Pt) {f : K} {n : ℤ} (a : ℂ) (h : (valAt p).atLeast f n) :
    (valAt p).atLeast (a • f) n := by
  change (valAt p).atLeast (constants C a*f) n
  intro ne
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp ne
  rw [(valAt p).product u v,scalar_value p a (fun e => u (by simp [e])),zero_add]
  exact h v

lemma cancel_lead (p : Pt) {f g : K} (ng : g ≠ 0)
    (h : (valAt p).atLeast f ((valAt p).o g)) :
    ∃ a : ℂ, (valAt p).atLeast (f-a • g) ((valAt p).o g + 1) := by
  let L := valAt p
  have div : inStalk C p (f/g) := by
    apply (actual_mem (smooth_dvr C) p _).mpr
    intro d
    have nf : f ≠ 0 := fun e => d (by simp [e])
    rw [LocalOrder.divO _ nf ng]
    exact sub_nonneg.mpr (h nf)
  obtain ⟨a,r⟩ := actual_residue (smooth_dvr C) p _ div
  refine ⟨a,?_⟩
  have m := L.mul r (show L.atLeast g (L.o g) from fun _ => le_rfl)
  rw [sub_mul,div_mul_cancel₀ f ng,add_comm] at m
  exact m

def boundedBy (E : Pt → ℕ) (f : K) : Prop :=
  ∀ p, (valAt p).atLeast f (-(E p:ℤ))

lemma bounded_sub {E : Pt → ℕ} {f g : K} (h : boundedBy E f) (k : boundedBy E g) (a : ℂ) :
    boundedBy E (f-a • g) := by
  intro p
  rw [sub_eq_add_neg,← neg_smul]
  exact (valAt p).add (h p) (scale_order p (-a) (k p))

theorem bounded_span (s : Finset Pt) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) :
    ∃ B : Finset K, B.card ≤ (∑ p ∈ s, E p) + 1 ∧
      ∀ f, boundedBy E f → f ∈ Submodule.span ℂ (B : Set K) := by
  classical
  generalize hn : ∑ p ∈ s, E p = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases z : ∀ p, E p = 0
    · refine ⟨{1}, by simp, fun f hf => ?_⟩
      obtain ⟨c,rfl⟩ := constant_of_all_stalks f (fun p =>
        (actual_mem (smooth_dvr C) p _).mpr (by simpa [z] using hf p))
      have m : (1:K) ∈ Submodule.span ℂ (({1} : Finset K) : Set K) :=
        Submodule.subset_span (by simp)
      have k := Submodule.smul_mem _ c m
      change constants C c * 1 ∈ _ at k
      rwa [mul_one] at k
    push Not at z
    obtain ⟨p,hp⟩ := z
    have mem : p ∈ s := Classical.byContradiction fun h => hp (out p h)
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
    have smaller (f : K) (hf : boundedBy E f)
        (u : (valAt p).atLeast f (-(E p:ℤ)+1)) : boundedBy F f := by
      intro q
      by_cases e : q = p
      · subst q
        intro ne
        have := u ne
        simp only [F,if_true]
        omega
      simpa [F,e] using hf q
    by_cases ex : ∃ g : K, boundedBy E g ∧ g ≠ 0 ∧ (valAt p).o g = -(E p:ℤ)
    · obtain ⟨g,hg,ng,v⟩ := ex
      refine ⟨insert g B, (Finset.card_insert_le _ _).trans (by omega), fun f hf => ?_⟩
      obtain ⟨a,r⟩ := cancel_lead p ng (f := f) (by rw [v]; exact hf p)
      rw [v] at r
      let M := Submodule.span ℂ ((insert g B : Finset K) : Set K)
      have m : f-a • g ∈ M := (Submodule.span_mono (show (B : Set K) ⊆
          ((insert g B : Finset K) : Set K) from fun x hx => Finset.mem_insert_of_mem hx))
          (b _ (smaller _ (bounded_sub hf hg a) r))
      have k : g ∈ M := Submodule.subset_span (by simp)
      change f ∈ M
      simpa using M.add_mem m (M.smul_mem a k)
    refine ⟨B,by omega,fun f hf => b _ (smaller f hf ?_)⟩
    intro ne
    have a := hf p ne
    have t : (valAt p).o f ≠ -(E p:ℤ) := fun e => ex ⟨f,hf,ne,e⟩
    omega

theorem count_bound {ι : Type} [Fintype ι] (b : ι → K) (li : LinearIndependent ℂ b)
    (s : Finset Pt) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) (ok : ∀ i, boundedBy E (b i)) :
    Fintype.card ι ≤ (∑ p ∈ s, E p) + 1 := by
  classical
  obtain ⟨B,hB,m⟩ := bounded_span s E out
  let M := Submodule.span ℂ (B : Set K)
  let v : ι → M := fun i => ⟨b i,m _ (ok i)⟩
  have hl : LinearIndependent ℂ v := LinearIndependent.of_comp M.subtype li
  have le : Module.finrank ℂ M ≤ B.card := by
    simpa using (finrank_span_le_card (R := ℂ) (B : Set K))
  exact hl.fintype_card_le_finrank.trans (le.trans hB)
end Geometry017.Direct
