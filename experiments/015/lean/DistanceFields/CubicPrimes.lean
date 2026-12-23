import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic

/-! A fresh prime with multiplicity one in the degree-twelve homogeneous factor. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open Polynomial

def hh {R : Type} [CommRing R] (x y : R) :=
  38900169*x^12 - 634168440*x^10*y^2 + 2085261552*x^8*y^4 - 2580885760*x^6*y^6 +
    1259099904*x^4*y^8 - 166656000*x^2*y^10 + 2560000*y^12

def hf : ℤ[X] := hh X 1
def hval (x : ℤ) := hf.eval x
def derivH (x : ℤ) := hf.derivative.eval x

theorem hval_eq (x : ℤ) : hval x = hh x 1 := by
  simp [hf,hval,hh]

-- An integral Bézout certificate, checked by polynomial expansion.
def bad : ℕ := 4768235364431151552750141452890767202713600000

private theorem bez (x : ℤ) :
    ((1862591939230918575293024005035455938560)*x^0 +
     (-47283315129156828026302785210971173635072)*x^2 +
     (155742369058433638693413390989758069294080)*x^4 +
     (-167700099945266688637188404298355365747072)*x^6 +
     (62967848397190093749096822797236606985280)*x^8 +
     (-4618101911135743279793966422548903985476)*x^10) * hval x +
    ((-1294455071989935693378484239161131760640)*x^1 +
     (12314422929062888154623376250750211507968)*x^3 +
     (-25984267537597348960201390488428951674240)*x^5 +
     (20903437829572072905461769264528561410784)*x^7 +
     (-6292965430321715017549753530153029431020)*x^9 +
     (384841825927978606649497201879075332123)*x^11) * derivH x = (bad : ℤ) := by
  unfold bad hval derivH hf hh
  simp [derivative_pow,derivative_mul]
  ring

private theorem step_dvd (x y : ℤ) : y ∣ hval (x+y) - hval x := by
  obtain ⟨c,h⟩ := hf.exists_mul_sq_add_linear_part_eq_eval_add x y
  exact ⟨c*y + derivH x, by unfold hval derivH; linear_combination h.symm⟩

-- Evaluate at 1 + 17 * H(1) * M. After dividing by H(1), the result is
-- 1 modulo M. Reduction modulo the evaluation point rules out both units.
private theorem schur (M : ℕ) (hm : M ≠ 0) :
    ∃ p w : ℕ, p.Prime ∧ ¬p ∣ M ∧ (p:ℤ) ∣ hval (1+17*(w:ℤ)) := by
  let w := 4111425*M
  let x : ℤ := 1+17*(w:ℤ)
  have hx : 7000000 < x := by unfold x w; omega
  have he : hval 1 = 4111425 := by norm_num [hval_eq,hh]
  obtain ⟨a,ha⟩ := step_dvd 1 (17*(w:ℤ))
  rw [he] at ha
  change hval x - _ = _ at ha
  let z : ℤ := 1+17*M*a
  have hz : hval x = 4111425*z := by
    unfold z
    unfold w at ha
    push_cast at ha
    linarith
  have hn : z.natAbs ≠ 1 := by
    intro h
    have hd := step_dvd 0 x
    rw [zero_add,hz,show hval 0 = 2560000 by norm_num [hval_eq,hh]] at hd
    have := Nat.le_of_dvd (show 0 < (4111425*z-2560000).natAbs by omega)
      (Int.natCast_dvd.mp (show (x.toNat:ℤ) ∣ 4111425*z-2560000 by rw [Int.toNat_of_nonneg (by omega)]; exact hd))
    omega
  obtain ⟨p,hp,hpz⟩ := Nat.exists_prime_and_dvd hn
  have hdz : (p:ℤ) ∣ z := Int.natCast_dvd.mpr hpz
  refine ⟨p,w,hp,?_,?_⟩
  · intro hpm
    have dv : (p:ℤ) ∣ (17:ℤ)*M*a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm) _) _
    have ho : (p:ℤ) ∣ 1 := by simpa [z] using dvd_sub hdz dv
    exact hp.not_dvd_one (by exact_mod_cast ho)
  · change (p:ℤ) ∣ hval x
    rw [hz]
    exact dvd_mul_of_dvd_right hdz _

-- If the first value is divisible by p², shift its argument by 17p.
-- The derivative is a unit modulo p by the certificate above.
theorem fresh_prime (M : ℕ) (hm : M ≠ 0) :
    ∃ p w : ℕ, p.Prime ∧ ¬p ∣ M ∧ (p:ℤ) ∣ hval (1+17*(w:ℤ)) ∧
      ¬ (p:ℤ)^2 ∣ hval (1+17*(w:ℤ)) := by
  obtain ⟨p,w,hp,havoid,h0⟩ := schur (17*bad*M) (by unfold bad; positivity)
  have out : ¬ p ∣ M := fun h => havoid (dvd_mul_of_dvd_right h _)
  have out' : ¬ p ∣ 17*bad := fun h => havoid (dvd_mul_of_dvd_left h _)
  let x : ℤ := 1+17*(w:ℤ)
  change (p:ℤ) ∣ hval x at h0
  by_cases h1 : (p:ℤ)^2 ∣ hval x
  · have hder : ¬ (p:ℤ) ∣ derivH x * 17 := by
      intro hd
      apply out'
      apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [← bez x,mul_add,mul_left_comm 17 _ (derivH x),mul_comm 17 (derivH x)]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _) (dvd_mul_of_dvd_right hd _)
    refine ⟨p,w+p,hp,out,?_⟩
    rw [show 1+17*((↑(w+p)):ℤ) = x+17*p by unfold x; push_cast; ring]
    obtain ⟨c,hc⟩ := hf.exists_mul_sq_add_linear_part_eq_eval_add x (17*p)
    change c*_ + derivH x * _ + hval x = hval _ at hc
    rw [← hc]
    have hv : (p:ℤ)^2 ∣ c*(17*(p:ℤ))^2 := by rw [mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hp1 : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow_self _ (by decide)
    refine ⟨dvd_add (dvd_add (hp1.trans hv) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)) h0,?_⟩
    intro h
    have hv' := dvd_sub (dvd_sub h h1) hv
    rw [add_sub_cancel_right,add_sub_cancel_left,← mul_assoc,pow_two] at hv'
    apply hder
    exact (mul_dvd_mul_iff_right (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mp hv'
  · exact ⟨p,w,hp,out,h0,h1⟩

/-- Simultaneously preserve the reduction modulo 17, the chosen lift modulo
p squared and a short real interval around 1. -/
theorem choose_params (M : ℕ) (hm : M ≠ 0) :
    ∃ p m n : ℕ, p.Prime ∧ ¬p ∣ M ∧
      (m : ZMod 17) = 1 ∧ (n : ZMod 17) = 1 ∧
      0 < n ∧ n ≤ m ∧ 1000*m ≤ 1001*n ∧
      (p:ℤ) ∣ hh (m:ℤ) n ∧ ¬(p:ℤ)^2 ∣ hh (m:ℤ) n := by
  obtain ⟨p,w,hp,out,hd,hs⟩ := fresh_prime M hm
  let n := 1+17*p^2*1000*(w+1)
  let m := n+17*w
  have hp2 : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  have h17 : (17 : ZMod 17) = 0 := by decide
  have hn : (n : ZMod 17) = 1 := by simp [n,h17]
  refine ⟨p,m,n,hp,out,by simp [m,hn,h17],hn,by unfold n; omega,by unfold m; omega,?_,?_⟩
  · unfold m n
    nlinarith [Nat.mul_le_mul_right (w+1) hp2]
  · have congruence (r : ℕ) (hr : r ∣ p^2) :
        ((r:ℤ) ∣ hh (m:ℤ) n) ↔ (r:ℤ) ∣ hval (1+17*(w:ℤ)) := by
      have zr : (p:ZMod r)^2 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact hr
      have zn : (n:ZMod r) = 1 := by simp [n,zr]
      have zm : (m:ZMod r) = 1+17*w := by simp [m,zn]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,hval_eq]
      simp only [hh]
      push_cast
      rw [zm,zn]
      simp
    rw [← Nat.cast_pow, congruence p (dvd_pow_self _ (by decide)),congruence (p^2) (dvd_refl _)]
    exact ⟨hd,hs⟩

theorem different {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : (p:ℤ) ∣ u) (hu' : ¬(p:ℤ)^2 ∣ u) (hv : ¬(p:ℤ) ∣ v)
    {r s : ℚ} (hr : r^2 * u ≠ 0) (e : r^2 * u = s^2 * v) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hs := e ▸ hr
  have hz : padicValInt p u = 1 := by
    have low : (p:ℤ)^1 ∣ u := by simpa using hu
    rw [padicValInt_dvd_iff] at low hu'
    omega
  have h := congrArg (padicValRat p) e
  rw [padicValRat.mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),
    padicValRat.mul (left_ne_zero_of_mul hs) (right_ne_zero_of_mul hs),
    padicValRat.of_int, padicValRat.of_int, hz, padicValInt.eq_zero_of_not_dvd hv,
    padicValRat.pow, padicValRat.pow] at h
  omega
end DistanceFields.IntegerCubic
