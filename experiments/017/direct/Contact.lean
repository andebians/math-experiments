import Differential
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}
variable (P : Place D) {t x v a b : K} {i j : ℕ}

lemma finite_bound (ha : D a = 0) (hb : D b = 0) (ne : a ≠ b)
    (ht : P.V t 0) (hx : P.V (t*x) 0)
    (h : P.V (t*line x v a) (2*i)) (k : P.V (t*line x v b) (2*j)) :
    P.V (t^4 * disc D x v) (i+j) := by
  have f := oneJet P h (j := 0) ht
  have g := oneJet P k (j := 0) ht
  have l := oneJet P (i := 0) (j := 0) hx ht
  have c : D (a-b) = 0 := by rw [map_sub,ha,hb,sub_self]
  have two : D 2 = 0 := by rw [show (2:K) = 1+1 by ring,map_add]; simp
  have z := scale P two (P.mul (jet P h k) l)
  have u := P.sub (scale P c (P.mul f g)) z
  have q := scale P (a := (a-b)⁻¹) (by simp [Derivation.leibniz_inv,c]) u
  convert q using 1
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr ne)]
  linear_combination t^4 * finite_pair D x v a b ha hb
  all_goals rfl

lemma infinity_bound (ha : D a = 0) (ht : P.V t (2*j)) (hx : P.V (t*x) 0)
    (h : P.V (t*line x v a) (2*i)) :
    P.V (t^4 * disc D x v) (i+j) := by
  have f := oneJet P h ht
  have g := oneJet P (i := 0) hx ht
  have r : P.V (t*(x-a)) (2*0) := by
    rw [mul_sub,mul_comm t a]
    exact P.sub hx (scale P ha (P.mono ht (Nat.zero_le _)))
  have four : D 4 = 0 := by rw [show (4:K) = 1+1+1+1 by ring]; simp
  have u := P.sub (P.mono (P.mul f f) (show i+j ≤ i+j+(i+j) by omega))
    (by simpa only [Nat.zero_add, Nat.add_zero] using scale P four (P.mul (jet P h r) g) : P.V (4*((t^2 * bracket D (line x v a) (x-a))*(t^2*D x))) (i+j))
  convert u using 1
  linear_combination t^4 * infinite_pair D x v a ha

end Geometry017.Direct
