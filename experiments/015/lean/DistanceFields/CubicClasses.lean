import DistanceFields.IntegerCubic
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The cubic discriminant via three embeddings, and its behaviour under field isomorphism. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open IntermediateField Polynomial Module

def delta {R : Type} [CommRing R] (b c d : R) :=
  b^2*c^2-4*c^3-4*b^3*d-27*d^2+18*b*c*d

private theorem vand {R : Type} [Field R] {n : ℕ} (hn : n = 3)
    (b c e : R) (x : Fin n → R) (hi : Function.Injective x)
    (h : ∀ i, x i ^ 3 + b*x i ^ 2 + c*x i + e = 0) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)^2) = delta b c e := by
  subst n
  have pair (i j : Fin 3) (hij : i ≠ j) :
      x i ^ 2 + x i*x j + x j^2 + b*(x i+x j) + c = 0 := by
    apply (mul_eq_zero.mp (show (x i - x j) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hi.ne hij))
    linear_combination h i - h j
  have a := pair 0 1 (by decide)
  have g := pair 0 2 (by decide)
  have hb : b = -(x 0+x 1+x 2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (show (1:Fin 3) ≠ 2 by decide)))
    linear_combination a - g
  subst b
  have hc : c = x 0*x 1+x 0*x 2+x 1*x 2 := by linear_combination a
  subst c
  have he : e = -(x 0*x 1*x 2) := by linear_combination h 0
  subst e
  rw [Fin.prod_univ_three, show Finset.Ioi (0:Fin 3) = {1,2} by decide,
    show Finset.Ioi (1:Fin 3) = {2} by decide, show Finset.Ioi (2:Fin 3) = ∅ by decide]
  simp [delta]
  ring

def cubic {R : Type} [CommRing R] (b c d : R) : R[X] :=
  X^3 + (C b * X^2 + C c * X + C d)

theorem basis_disc {y : ℝ} (hi : IsIntegral ℚ y) (b c d : ℚ)
    (hm : minpoly ℚ y = cubic b c d) (hn : (minpoly ℚ y).natDegree = 3) :
    Algebra.discr ℚ (adjoin.powerBasis hi).basis = delta b c d := by
  classical
  let L := ℚ⟮y⟯
  let pb := adjoin.powerBasis hi
  let E := AlgebraicClosure ℚ
  let : FiniteDimensional ℚ L := pb.finite
  let e : Fin pb.dim ≃ (L →ₐ[ℚ] E) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, AlgHom.card]; exact pb.finrank.symm)
  apply (algebraMap ℚ E).injective
  rw [Algebra.discr_powerBasis_eq_prod ℚ E pb e]
  simp only [delta,map_sub,map_mul,map_pow,map_add,map_ofNat]
  apply vand (by rw [adjoin.powerBasis_dim, hn] : pb.dim = 3)
    _ _ _ (fun i => e i pb.gen)
  · exact fun i j hij => e.injective (pb.algHom_ext hij)
  · intro i
    have eq := IntermediateField.aeval_gen_minpoly ℚ y
    rw [hm] at eq
    have hv := congrArg (e i) eq
    simp [cubic, map_add, map_mul, map_pow] at hv
    change (e i (AdjoinSimple.gen ℚ y))^3 + _ + _ + _ = 0
    simpa [pb,adjoin.powerBasis_gen,add_assoc] using hv

theorem disc_transfer {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (u : Basis (Fin 3) ℚ K) (v : Basis (Fin 3) ℚ L) (e : K ≃ₐ[ℚ] L) :
    ∃ r : ℚ, Algebra.discr ℚ u = r^2 * Algebra.discr ℚ v := by
  refine ⟨(v.toMatrix (e ∘ u)).det, ?_⟩
  rw [Algebra.discr_eq_discr_of_algEquiv u e, ← Algebra.discr_of_matrix_vecMul,
    Basis.toMatrix_map_vecMul]
end DistanceFields.IntegerCubic
