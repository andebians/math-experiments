/-
The squared-distance polynomials `(x - u i) ^ 2 + (y - v i) ^ 2` are square-independent in the
field `ℂ(x, y)` (first half of Lemma 3.1 of the note).
-/
import CrossDist.Multiquadratic

set_option autoImplicit false

namespace CrossDist

open MvPolynomial

variable {n : ℕ}

/-- The polynomial `(x - u) ^ 2 + (y - v) ^ 2` in the two coordinates of the plane. -/
noncomputable def sqDistPoly (u v : ℂ) : MvPolynomial (Fin 2) ℂ :=
  (X 0 - C u) ^ 2 + (X 1 - C v) ^ 2

/-- The substitution `x = (t + w) / 2`, `y = -I (t - w) / 2` (that is, `x + I y = t` and
`x - I y = w`) turns
`(x - u) ^ 2 + (y - v) ^ 2 = ((x + I y) - (u + I v)) * ((x - I y) - (u - I v))`
into the constant `w - (u - I v)` times the linear polynomial `t - (u + I v)` of `ℂ[t]`. -/
private theorem sqDistPoly_aeval (w u v : ℂ) :
    MvPolynomial.aeval
        ![Polynomial.C (1 / 2 : ℂ) * (Polynomial.X + Polynomial.C w),
          Polynomial.C (-Complex.I / 2) * (Polynomial.X - Polynomial.C w)] (sqDistPoly u v) =
      Polynomial.C (w - (u - Complex.I * v)) *
        (Polynomial.X - Polynomial.C (u + Complex.I * v)) := by
  -- two polynomials over the infinite field `ℂ` with the same values are equal
  refine Polynomial.funext fun z => ?_
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, sqDistPoly, Fin.isValue, map_add,
    map_pow, map_sub, aeval_X, Matrix.cons_val_zero, algHom_C, Polynomial.algebraMap_eq,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  -- `(2⁻¹ * (z + w) - u) ^ 2 + (-I / 2 * (z - w) - v) ^ 2 = (w - (u - I * v)) * (z - (u + I * v))`
  linear_combination ((z - w) ^ 2 / 4 + v ^ 2) * Complex.I_sq

variable (u v : Fin n → ℂ)

/-- No non-empty product of the polynomials `(x - u i) ^ 2 + (y - v i) ^ 2` is a square in the
polynomial ring `ℂ[x, y]`. -/
theorem not_isSquare_prod_sqDistPoly (hinj : Function.Injective fun i => u i + Complex.I * v i)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ¬ IsSquare (∏ i ∈ S, sqDistPoly (u i) (v i)) := by
  rintro ⟨Q, hQ⟩
  -- choose `w` different from all the numbers `u i - I * v i` with `i ∈ S`
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (S.image fun i => u i - Complex.I * v i)
  have hc : (∏ i ∈ S, (w - (u i - Complex.I * v i))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi h0
    exact hw (Finset.mem_image.2 ⟨i, hi, (sub_eq_zero.1 h0).symm⟩)
  -- the substitution `x = (t + w) / 2`, `y = -I (t - w) / 2`, a homomorphism `ℂ[x, y] → ℂ[t]`
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval
      ![Polynomial.C (1 / 2 : ℂ) * (Polynomial.X + Polynomial.C w),
        Polynomial.C (-Complex.I / 2) * (Polynomial.X - Polynomial.C w)]
  -- it maps the product to a non-zero constant times a product of distinct linear factors
  have hψ : ψ Q * ψ Q = Polynomial.C (∏ i ∈ S, (w - (u i - Complex.I * v i))) *
      ∏ i ∈ S, (Polynomial.X - Polynomial.C (u i + Complex.I * v i)) := by
    rw [← map_mul, ← hQ, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => sqDistPoly_aeval w (u i) (v i)
  -- the product of the linear factors is separable, hence squarefree
  have hsq : Squarefree (∏ i ∈ S, (Polynomial.X - Polynomial.C (u i + Complex.I * v i))) := by
    refine (Polynomial.separable_prod_X_sub_C_iff'.2 ?_).squarefree
    intro i _ j _ hij
    exact hinj hij
  -- `ψ Q * ψ Q` divides it, so `ψ Q` is a unit
  have hunit : IsUnit (ψ Q) := by
    apply hsq
    refine ⟨Polynomial.C (∏ i ∈ S, (w - (u i - Complex.I * v i)))⁻¹, ?_⟩
    rw [hψ, mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]
  -- so the product of the linear factors is a unit, and so is each factor, which is absurd
  have hprod : IsUnit (Polynomial.C (∏ i ∈ S, (w - (u i - Complex.I * v i))) *
      ∏ i ∈ S, (Polynomial.X - Polynomial.C (u i + Complex.I * v i))) := by
    rw [← hψ]
    exact hunit.mul hunit
  obtain ⟨i, hi⟩ := hS
  exact Polynomial.not_isUnit_X_sub_C (u i + Complex.I * v i) <|
    isUnit_of_dvd_unit
      (Finset.dvd_prod_of_mem (fun i => Polynomial.X - Polynomial.C (u i + Complex.I * v i)) hi)
      (isUnit_of_mul_isUnit_right hprod)

/-- No non-empty product of the functions `(x - u i) ^ 2 + (y - v i) ^ 2` is a square in the
field `ℂ(x, y)`. -/
theorem sqIndep_sqDistPoly (hinj : Function.Injective fun i => u i + Complex.I * v i) :
    SqIndep fun i => algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
      (sqDistPoly (u i) (v i)) := by
  rintro S hS ⟨q, hq⟩
  rw [← map_prod] at hq
  -- `q ^ 2` lies in the polynomial ring `ℂ[x, y]`, which is integrally closed (it is a UFD),
  -- so `q` itself is a polynomial `q₀`
  have hint : IsIntegral (MvPolynomial (Fin 2) ℂ) (q ^ 2) := by
    rw [pow_two, ← hq]
    exact isIntegral_algebraMap
  obtain ⟨q₀, rfl⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (n := 2) two_pos hint
  -- and the product is the square of `q₀` already in `ℂ[x, y]`
  rw [← map_mul] at hq
  exact not_isSquare_prod_sqDistPoly u v hinj S hS
    ⟨q₀, IsFractionRing.injective (MvPolynomial (Fin 2) ℂ)
      (FractionRing (MvPolynomial (Fin 2) ℂ)) hq⟩

end CrossDist
