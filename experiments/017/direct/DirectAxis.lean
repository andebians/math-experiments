import Reduction
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

def PlaneInput (D : Derivation ℂ K K) : Prop :=
  ∀ x v : K, D x ≠ 0 → ∀ a r : Fin 8 → K, Function.Injective a →
    (∀ i, D (a i) = 0) → (∀ i, r i^2 = line x v (a i)) →
    (∀ i, line x v (a i) ≠ 0) → Nonempty (Plane D x v a)

theorem axis [CharZero K] (I : FibreInput D) (J : PlaneInput D)
    (x v : K) (a r : Fin 8 → K)
    (ha : ∀ i, D (a i) = 0) (ia : Function.Injective a)
    (eq : ∀ i, r i^2 = line x v (a i)) (nc : D x ≠ 0 ∨ D v ≠ 0) : v = 0 := by
  have dx : D x ≠ 0 := fun e => (nc.resolve_left (not_not.mpr e)) (fixed I x v a r e ha ia eq)
  by_contra hv
  have ex : ∃ c : K, D c = 0 ∧ line x v c = 0 := by
    by_cases h : ∀ i, line x v (a i) ≠ 0
    · obtain ⟨B⟩ := J x v dx a r ia ha eq h
      exact tangent D x v dx hv (disc_zero ha ia B)
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨a i,ha i,hi⟩
  obtain ⟨c,dc,h⟩ := ex
  have two : D 2 = 0 := by rw [show (2:K) = 1+1 by ring,map_add]; simp
  have d := many I (2*x) (fun i => a i+c) (fun i => c-a i) r
    (fun i => by simp [ha,dc]) (fun i => by simp [ha,dc])
    (fun i j e => ia (add_right_cancel e)) (fun i j e => ia (sub_right_inj.mp e))
    (fun i => by rw [eq]; unfold line at *; linear_combination -h)
  rw [Derivation.leibniz,two,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at d
  exact mul_ne_zero two_ne_zero dx d

theorem graph_nonconstant (I : FibreInput D) (z w : K) (a b r : Fin 8 → K)
    (ha : ∀ i, D (a i) = 0) (hb : ∀ i, D (b i) = 0)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (eq : ∀ i, r i^2 = (z-a i)*(w-b i)) (nc : D z ≠ 0 ∨ D w ≠ 0) :
    D z ≠ 0 ∧ D w ≠ 0 := by
  constructor
  · intro dz
    exact (nc.resolve_left (not_not.mpr dz)) (many I w b (fun i => z-a i) r hb
      (fun i => by simp [dz,ha]) (fun i j e => ib e)
      (fun i j e => ia (sub_right_inj.mp e)) (fun i => (eq i).symm))
  · intro dw
    exact (nc.resolve_right (not_not.mpr dw)) (many I z a (fun i => w-b i) r ha
      (fun i => by simp [dw,hb]) ia
      (fun i j e => ib (sub_right_inj.mp e)) (fun i => by rw [eq,mul_comm]))
end Geometry017.Direct
