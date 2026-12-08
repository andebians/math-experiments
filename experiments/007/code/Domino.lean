-- UNCHECKED DRAFT. Use the pinned statement mirror's toolchain.
import Statements.AbcInequalityRationals
import Statements.FueterPolyaExplicit
namespace Domino
open AbcInequalityRationals.AbcStatement
noncomputable def K : ℝ := (tower 3 90 : ℕ)
theorem normalized_bound (hABC : AbcInequalityRationals.Statement)
    (a b c n : ℕ) (M g R : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hsum : a + b = c)
    (hg : 0 ≤ g)
    (hM : M ^ n ≤ g * (c : ℝ))
    (hR : (naturalRadical (a * b * c) : ℝ) ≤ R) :
    M ^ n ≤ g * (K * R ^ (2 : ℕ)) := by
  have h0 := hABC 0 a b c ha hb hab hsum
  change (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^
    (1 + 1 / ((0 : ℝ) + 1)) at h0
  rw [show (1 + 1 / ((0 : ℝ) + 1)) = (2 : ℝ) by norm_num,
    Real.rpow_two] at h0
  have hr : 0 ≤ (naturalRadical (a * b * c) : ℝ) := by positivity
  have hRpos : 0 ≤ R := hr.trans hR
  have hsq : (naturalRadical (a * b * c) : ℝ) ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (add_nonneg hRpos hr)]
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    M ^ n ≤ g * (c : ℝ) := hM
    _ ≤ g * (K * (naturalRadical (a * b * c) : ℝ) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left h0 hg
    _ ≤ g * (K * R ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hk) hg

theorem cancel_six (M H : ℝ) (n : ℕ) (hM : 0 < M)
    (h : M ^ (n + 6) ≤ 27 * K * H ^ (6 : ℕ) * M ^ (6 : ℕ)) :
    M ^ n ≤ 27 * K * H ^ (6 : ℕ) := by
  rw [pow_add] at h
  exact (mul_le_mul_right (pow_pos hM 6)).mp h

theorem unique_decode (hI : FueterPolyaExplicit.Statement)
    (n : ℕ) (hn : Odd n) (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n)
    (p q : ℚ × ℚ)
    (hp : p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n) :
    p = q := by
  exact hI n hn hN hp
#print axioms normalized_bound
#print axioms cancel_six
#print axioms unique_decode
end Domino