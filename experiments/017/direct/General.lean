import DirectAxis
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}
variable {m : ℕ}

lemma dr_zero {r : K} (h : D (r^2) = 0) : D r = 0 := by
  by_cases e : r = 0
  · rw [e,map_zero]
  rw [pow_two,Derivation.leibniz,smul_eq_mul,← two_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_left e

omit [CharZero K] in
lemma moving (nz : D ≠ 0) (r : Fin m → K)
    (gen : IntermediateField.adjoin ℂ (Set.range r) = ⊤) :
    ∃ i, D (r i) ≠ 0 := by
  by_contra! h
  apply nz
  ext x
  change D x = 0
  have hx : x ∈ IntermediateField.adjoin ℂ (Set.range r) := by rw [gen]; trivial
  exact IntermediateField.adjoin_induction ℂ (p := fun y _ => D y = 0)
    (by rintro _ ⟨i,rfl⟩; exact h i) (D.map_algebraMap)
    (by intros; simp_all only [map_add,add_zero])
    (fun a _ ha => by simp [Derivation.leibniz_inv,ha])
    (fun a b _ _ ha hb => by simp [Derivation.leibniz,ha,hb]) hx

theorem axis_general (nz : D ≠ 0) (I : FibreInput D) (J : PlaneInput D)
    (hm : 8 ≤ m) (x v : K) (a r : Fin m → K)
    (ha : ∀ i, D (a i) = 0) (ia : Function.Injective a)
    (gen : IntermediateField.adjoin ℂ (Set.range r) = ⊤)
    (eq : ∀ i, r i^2 = (x-a i)^2 + v) : v = 0 := by
  let e := Fin.castLE hm
  apply axis I J x v (a ∘ e) (r ∘ e) (fun i => ha (e i))
    (ia.comp (Fin.castLE_injective hm)) (fun i => eq (e i))
  obtain ⟨i,h⟩ := moving nz r gen
  by_contra! k
  apply h
  apply dr_zero
  rw [eq]
  simp [pow_two,Derivation.leibniz,k.1,k.2,ha]

theorem graph_general (nz : D ≠ 0) (I : FibreInput D) (hm : 8 ≤ m)
    (z w : K) (a b r : Fin m → K)
    (ha : ∀ i, D (a i) = 0) (hb : ∀ i, D (b i) = 0)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (gen : IntermediateField.adjoin ℂ (Set.range r) = ⊤)
    (eq : ∀ i, r i^2 = (z-a i)*(w-b i)) : D z ≠ 0 ∧ D w ≠ 0 := by
  let e := Fin.castLE hm
  apply graph_nonconstant I z w (a ∘ e) (b ∘ e) (r ∘ e) (fun i => ha (e i))
    (fun i => hb (e i)) (ia.comp (Fin.castLE_injective hm))
    (ib.comp (Fin.castLE_injective hm)) (fun i => eq (e i))
  obtain ⟨i,h⟩ := moving nz r gen
  by_contra! k
  apply h
  apply dr_zero
  rw [eq]
  simp [Derivation.leibniz,k.1,k.2,ha,hb]

#check axis_general
#check graph_general
#print axioms finite_bound
#print axioms infinity_bound
#print axioms tangent
#print axioms disc_zero
#print axioms four
#print axioms axis_general
#print axioms graph_general
end Geometry017.Direct
