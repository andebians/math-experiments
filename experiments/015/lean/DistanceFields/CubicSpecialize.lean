import DistanceFields.CubicClasses
import DistanceFields.CubicPrimes

/-! Specialisation of the homogeneous cubic, its real root, and its discriminant class. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open IntermediateField Polynomial Module

variable {R : Type} [CommRing R]

-- Multiply P_(m/n) by n⁴, then change variables to Y = aa * X.
-- The resulting monic cubic has remaining coefficients bb, cc, ee.
def aa (m n : R) := 16*n^4 - 9*m^4
def dd (m n : R) := 520*m^2*n^2 - 416*n^4
def bb (m n : R) := dd m n - 26*aa m n
def cc (m n : R) := aa m n * (25*aa m n - 26*dd m n + 2304*m^4)
def ee (m n : R) := (aa m n)^2 * (25*dd m n)

theorem homogeneous (m n : ℚ) :
    delta (bb m n) (cc m n) (ee m n) =
      (aa m n * (24*(5*m^2-4*n^2)))^2 * hh m n := by
  unfold delta aa bb cc ee dd hh
  simp only [aa]
  ring

theorem root_near (z : ℝ) (lo : 1 ≤ z) (hi : 1000*z ≤ 1001) :
    ∃ t : ℝ, 0 < t ∧ 0 < k z*t + d z ∧ P z t = 0 := by
  have h1 : 1 ≤ z^2 := by nlinarith
  have h2 : z^2 ≤ 1003/1000 := by nlinarith
  have h3 : z^4 ≤ 1007/1000 := by nlinarith [sq_nonneg (z^2), pow_two (z^2)]
  have h4 : 1 ≤ z^4 := by nlinarith
  have h5 : 0 ≤ P z 5 := by unfold P k d; linarith
  have h7 : P z 7 ≤ 0 := by unfold P k d; linarith
  have hc : Continuous (P z) := by unfold P; fun_prop
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' (by norm_num : (5:ℝ) ≤ 7) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P z 7) (P z 5) from ⟨h7,h5⟩)
  have hk : 0 < k z := by unfold k; linarith
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  exact ⟨t,ht',add_pos (mul_pos hk ht') (by unfold d; linarith),h⟩

private theorem monic_irred (m n : ℕ) (hm : (m:ZMod 17) = 1) (hn : (n:ZMod 17) = 1) :
    Irreducible (cubic (bb (m:ℚ) n) (cc (m:ℚ) n) (ee (m:ℚ) n)) := by
  let f : ℤ[X] := cubic (bb (m:ℤ) n) (cc (m:ℤ) n) (ee (m:ℤ) n)
  have hf : f.Monic := by apply monic_X_pow_add; compute_degree!
  have hd : f.natDegree = 3 := by unfold f cubic; compute_degree!
  have hi : Irreducible f := by
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 17)) f hf
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hf.natDegree_map,hd]; decide
    · intro x
      simp only [IsRoot.def,f,cubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        map_X,map_C,eval_add,eval_pow,eval_X,eval_C,eval_mul, Int.coe_castRingHom]
      unfold bb cc ee aa dd
      push_cast
      rw [hm,hn]
      revert x
      decide
  have hi' := (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  simpa [f,cubic,bb,cc,ee,aa,dd,map_ofNat] using hi'

/-- The discriminant in a rational basis belongs to the square class of v. -/
def Certified (K : IntermediateField ℚ ℝ) (v : ℤ) : Prop :=
  finrank ℚ K = 3 ∧ ∃ (u : Basis (Fin 3) ℚ K) (r : ℚ), Algebra.discr ℚ u = r^2 * v

theorem certify (m n : ℕ) (hm : (m:ZMod 17) = 1) (hn : (n:ZMod 17) = 1)
    (hn' : 0 < n) {t : ℝ} (hp : P (m/n) t = 0) :
    Certified ℚ⟮t⟯ (hh (m:ℤ) n) := by
  let a := aa (m:ℤ) n
  have ha : a ≠ 0 := by
    intro h
    have e := congrArg (Int.castRingHom (ZMod 17)) h
    simp [a,aa,hm,hn] at e
    revert e
    decide
  let y : ℝ := a * t
  let f : ℚ[X] := cubic (bb (m:ℚ) n) (cc (m:ℚ) n) (ee (m:ℚ) n)
  have hf : f.Monic := by apply monic_X_pow_add; compute_degree!
  have hd : f.natDegree = 3 := by unfold f cubic; compute_degree!
  have eq : aeval y f = 0 := by
    simp [f,cubic,y,a,bb,cc,ee,aa,dd]
    unfold P k d at hp
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have ep := congrArg (fun v : ℝ => (n:ℝ)^4 * v) hp
    field_simp at ep
    linear_combination ((16*(n:ℝ)^4-9*(m:ℝ)^4)^2) * ep / 32
  have he : ℚ⟮t⟯ = ℚ⟮y⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · have h := mem_adjoin_simple_self ℚ y
      have hv : y/a ∈ ℚ⟮y⟯ := div_mem h (intCast_mem _ _)
      simpa [y,mul_div_cancel_left₀ _ (by exact_mod_cast ha : (a:ℝ) ≠ 0)] using hv
    · exact mul_mem (intCast_mem _ _) (mem_adjoin_simple_self ℚ _)
  rw [he]
  have hi : IsIntegral ℚ y := ⟨_,hf,eq⟩
  have hmin : minpoly ℚ y = f := (minpoly.eq_of_irreducible_of_monic
    (monic_irred m n hm hn) eq hf).symm
  have hdeg : (minpoly ℚ y).natDegree = 3 := hmin ▸ hd
  let pb := adjoin.powerBasis hi
  let e : Fin pb.dim ≃ Fin 3 := finCongr (by rw [adjoin.powerBasis_dim,hdeg])
  refine ⟨(adjoin.finrank hi).trans hdeg, pb.basis.reindex e,
    aa (m:ℚ) n * (24*(5*(m:ℚ)^2-4*(n:ℚ)^2)), ?_⟩
  rw [Basis.coe_reindex, Algebra.discr_reindex, basis_disc hi _ _ _ hmin hdeg,homogeneous]
  simp [hh]
end DistanceFields.IntegerCubic
