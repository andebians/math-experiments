import Mathlib
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K)

def disc (x v : K) := D v ^ 2 + 4*v*D x ^ 2
def bracket (f g : K) := D f*g - f*D g
def line (x v a : K) := (x-a)^2 + v

lemma dline (x v a : K) (ha : D a = 0) :
    D (line x v a) = 2*(x-a)*D x + D v := by
  simp [line,pow_two,Derivation.leibniz,ha]
  ring

lemma finite_pair (x v a b : K) (ha : D a = 0) (hb : D b = 0) :
    (a-b) * disc D x v =
    (a-b) * (D (line x v a) * D (line x v b)) -
    2 * (bracket D (line x v a) (line x v b) * D x) := by
  unfold bracket disc
  rw [dline D _ _ _ ha,dline D _ _ _ hb]
  unfold line
  ring

lemma infinite_pair (x v a : K) (ha : D a = 0) :
    disc D x v = D (line x v a) * D (line x v a) -
    4 * (bracket D (line x v a) (x-a) * D x) := by
  unfold bracket disc
  rw [dline D _ _ _ ha,map_sub,ha]
  unfold line
  ring

theorem tangent [CharZero K] (x v : K) (dx : D x ≠ 0) (hv : v ≠ 0) (h : disc D x v = 0) :
    ∃ c : K, D c = 0 ∧ line x v c = 0 := by
  let y := -(D v)/(2 * D x)
  have ey : y * (2 * D x) = -D v := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero dx)
  have sq : y^2 = -v := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero dx))
    rw [← mul_pow,ey]
    unfold disc at h
    linear_combination h
  have yn : y ≠ 0 := fun e => hv (by rw [e] at sq; simpa using sq.symm)
  have dy := congrArg D sq
  rw [pow_two,Derivation.leibniz,map_neg,smul_eq_mul] at dy
  have eq : D y = D x := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero yn)
    linear_combination dy - ey
  exact ⟨x-y, by rw [map_sub,eq,sub_self], by simp [line,sq]⟩
end Geometry017.Direct

namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K)
structure Place where
  V : K → ℕ → Prop
  mono : ∀ {f i j}, V f i → j ≤ i → V f j
  mul : ∀ {f g i j}, V f i → V g j → V (f*g) (i+j)
  sub : ∀ {f g i}, V f i → V g i → V (f-g) i
  constant : ∀ {a}, D a = 0 → V a 0
  diff : ∀ {f n}, V f (2*n) → V (D f) n

variable {D} (P : Place D)
theorem jet {t f g : K} {i j : ℕ} (hf : P.V (t*f) (2*i)) (hg : P.V (t*g) (2*j)) :
    P.V (t^2 * bracket D f g) (i+j) := by
  have h := P.sub (P.mul (P.diff hf) (P.mono hg (show j ≤ 2*j by omega)))
    (P.mul (P.mono hf (show i ≤ 2*i by omega)) (P.diff hg))
  convert h using 1
  simp only [bracket,Derivation.leibniz,smul_eq_mul]
  ring

theorem oneJet {t f : K} {i j : ℕ} (hf : P.V (t*f) (2*i)) (hg : P.V t (2*j)) :
    P.V (t^2 * D f) (i+j) := by
  simpa [bracket] using jet P hf (show P.V (t*1) (2*j) by simpa using hg)

theorem scale {a f : K} {i : ℕ} (ha : D a = 0) (h : P.V f i) :
    P.V (a*f) i := by simpa using P.mul (P.constant ha) h
end Geometry017.Direct
