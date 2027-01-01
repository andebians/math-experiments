import Trace017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma generator_parameter (p : Pt) {x t : K} (gen : baseField x = ⊤)
    (mem : x ∈ baseField t) (nt : t ≠ 0) (pos : 0 < (valAt p).o t) :
    (valAt p).o t = 1 := by
  classical
  have sub : baseField x ≤ baseField t := by
    apply IntermediateField.adjoin_le_iff.mpr
    simpa using mem
  obtain ⟨z,nz,oz⟩ := (valAt p).param
  have hz : z ∈ baseField t := sub (by rw [gen];trivial)
  obtain ⟨k,h⟩ := rational_orders {p} (Finset.singleton_nonempty p) nt
    (fun q e => by rw [Finset.mem_singleton.mp e];exact pos) nz hz
  have e := h p (by simp)
  rw [oz] at e
  have hk : 0 < k := pos_of_mul_pos_left (by rw [← e];decide : 0 < k * (valAt p).o t) pos.le
  have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) pos.le
  rw [one_mul,← e] at this
  omega

theorem rational_coefficient {x a : K} (gen : baseField x = ⊤)
    (mov : ∀ c, constants C c ≠ x) (na : a ≠ 0)
    (reg : ∀ p, RegDiff C p (a • KaehlerDifferential.D ℂ K x)) (p : Pt) :
    0 ≤ (valAt p).o a ∧ ((valAt p).o x < 0 → 0 < (valAt p).o a) := by
  have nx : x ≠ 0 := fun e => mov 0 (by rw [e,map_zero])
  by_cases neg : (valAt p).o x < 0
  · have mem : x ∈ baseField x⁻¹ := by
      simpa using (baseField x⁻¹).inv_mem (base_mem x⁻¹)
    have nt := inv_ne_zero nx
    have ot := generator_parameter p gen mem nt (by rw [LocalOrder.invO _ nx];omega)
    obtain ⟨D,dt,_⟩ := parameter_derivation p nt ot
    have h := reg p
    rw [reg_iff_derivative p nt ot D dt,D.liftKaehlerDifferential.map_smul,
      D.liftKaehlerDifferential_comp_D,smul_eq_mul,actual_mem (smooth_dvr C)] at h
    have e : D x = -(x^2) := by
      have v := D.leibniz_inv x⁻¹
      rw [inv_inv,dt,smul_eq_mul,mul_one] at v
      exact v
    rw [e] at h
    have u := h (mul_ne_zero na (neg_ne_zero.mpr (pow_ne_zero 2 nx)))
    change 0 ≤ (valAt p).o (a * -(x^2)) at u
    rw [LocalOrder.product _ na (neg_ne_zero.mpr (pow_ne_zero 2 nx)),LocalOrder.neg,
      ord_power nx] at u
    omega
  obtain ⟨c,v⟩ := value_of_regular p (x := x) (fun _ => le_of_not_gt neg)
  have nt := shift_nonzero mov c
  have mem : x ∈ baseField (x-constants C c) := by
    let F := baseField (x-constants C c)
    have h := F.add_mem (base_mem (x-constants C c))
      (show constants C c ∈ F from F.algebraMap_mem c)
    rwa [sub_add_cancel] at h
  have ot := generator_parameter p gen mem nt (v.modP nt)
  obtain ⟨D,dt,_⟩ := parameter_derivation p nt ot
  have h := reg p
  rw [reg_iff_derivative p nt ot D dt,D.liftKaehlerDifferential.map_smul,
    D.liftKaehlerDifferential_comp_D,smul_eq_mul,actual_mem (smooth_dvr C)] at h
  rw [map_sub,show D (constants C c) = 0 from D.map_algebraMap c,sub_zero] at dt
  rw [dt,mul_one] at h
  exact ⟨h na,fun e => (neg e).elim⟩

theorem genus_of_generator {x : K} (gen : baseField x = ⊤)
    (mov : ∀ c, constants C c ≠ x) : genus C = 0 := by
  obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) x mov
  change (valAt p).o x < 0 at hp
  have nx : x ≠ 0 := fun e => mov 0 (by rw [e,map_zero])
  have dx : KaehlerDifferential.D ℂ K x ≠ 0 := by
    obtain ⟨D,nd⟩ := derivation_exists C
    have o : 0 < (valAt p).o x⁻¹ := by rw [LocalOrder.invO _ nx];omega
    have ne := positive_derivative p D nd (inv_ne_zero nx) o
    intro e
    have v := D.liftKaehlerDifferential_comp_D x
    rw [e,map_zero] at v
    exact ne (by rw [Derivation.leibniz_inv,← v,smul_zero])
  unfold genus
  apply rank_zero_iff_forall_zero.mpr
  intro w
  obtain ⟨a,e⟩ := differential_ratio (α := genericForm C w) dx
  apply genericForm_injective C
  rw [map_zero,← e]
  by_cases na : a = 0
  · rw [na,zero_smul]
  have k := rational_coefficient gen mov na (fun q => by rw [e];exact generic_regular C q w)
  obtain ⟨c,h⟩ := constant_of_all_stalks (C := C) a
    (fun q => (actual_mem (smooth_dvr C) q _).mpr (fun _ => (k q).1))
  have z := scalar_positive p c (by rw [h];exact fun _ => (k p).2 hp)
  rw [z,map_zero] at h
  exact (na h.symm).elim

theorem signed_genus_zero {m : ℕ} (a : Fin m → ℂ)
    (r : Fin m → K) (model : PresentsCurve C r)
    (s : Signed (fun i => constants C (a i)) r) : genus C = 0 := by
  obtain ⟨x,e,he,hr⟩ := s
  have mov : ∀ c, constants C c ≠ x := by
    intro c h
    obtain ⟨i,hi⟩ := model.2.2.1
    rcases he i with t|t
    · apply hi (c-a i)
      rw [hr,t,one_mul,map_sub,h]
    apply hi (-(c-a i))
    rw [hr,t,neg_one_mul,map_neg,map_sub,h]
  apply genus_of_generator _ mov
  let E := baseField x
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z (⟨c,rfl⟩ | ⟨i,rfl⟩)
    · exact E.algebraMap_mem c
    rw [hr]
    apply E.mul_mem _ (E.sub_mem (base_mem x) (E.algebraMap_mem (a i)))
    rcases he i with t|t
    · rw [t];exact E.one_mem
    rw [t];exact E.neg_mem E.one_mem
  rw [model.2.2.2] at sub
  exact top_unique (fun y _ => sub (Subfield.mem_top y))

theorem partB_complete : PartB := by
  intro m a hm ha X inst r model lift
  have := model.1
  have := model.2.1
  refine ⟨signed_complete m a hm ha X r model lift,fun s => ?_⟩
  rw [signed_genus_zero (fun i => (a i : ℂ)) r model s]
  exact zero_le

theorem axis_genus_zero (m : ℕ) (a : Fin m → ℝ)
    (hm : 8 ≤ m) (ha : Function.Injective a)
    (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField)
    (model : PresentsCurve X r)
    (lift : ∃ x q : X.left.functionField, ∀ i, r i ^ 2 = (x - constants X (a i))^2 + q)
    (g : genus X ≤ 1) : genus X = 0 := by
  have := model.1
  have := model.2.1
  exact signed_genus_zero (fun i => (a i : ℂ)) r model
    ((partB_complete m a hm ha X r model lift).mp g)

end Geometry017.Direct
