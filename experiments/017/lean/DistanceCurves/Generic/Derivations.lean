import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-!
# Anchors on a line: the discriminant of the distance equations

Let `D` be a derivation of a field `K` and `r i ^ 2 = (x - a i) ^ 2 + v` with constants `a i`. If orders
of functions behave as on a smooth proper curve with a global vector field `D` (structure `Orders`),
then `v = 0` as soon as there are eight anchors (`axis_general`).

* `disc D x v = (D v) ^ 2 + 4 v (D x) ^ 2` has too many zeros over the anchors and over infinity, so it
  vanishes (`disc_zero`). This expression and the argument go back to Vojta, Pasten and
  Shlapentokh-Vidaux.
* If it vanishes, then `(x - c) ^ 2 + v = 0` for a constant `c` (`tangent`), and the `r i ^ 2` are
  constant multiples of `2 x - (a i + c)`.
* A nonconstant function minus `b` is a square for at most three constants `b` (`four`, `few`).
-/

set_option autoImplicit false

/-! ### Differential -/

section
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
end
end

/-! ### Contact -/

section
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
end
end

/-! ### Count -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

/-- All places, with a finite set containing the contacts being counted.
The budget applies only to sections regular at *every* place. -/
structure System (D : Derivation ℂ K K) where
  Pt : Type
  P : Pt → Place D
  t : Pt → K
  s : Finset Pt
  d : ℕ
  pos : 0 < d
  budget : ∀ (f : K) (k : ℕ) (n : Pt → ℕ), f ≠ 0 →
    (∀ p, (P p).V ((t p)^k*f) (n p)) → ∑ p ∈ s, n p ≤ k*d

structure Plane (D : Derivation ℂ K K) (x v : K) (a : Fin 8 → K) extends System D where
  n : Pt → Fin 8 → ℕ
  inf : Pt → ℕ
  hx : ∀ p, (P p).V (t p*x) 0
  ht : ∀ p, (P p).V (t p) (2*inf p)
  hf : ∀ p i, (P p).V (t p*line x v (a i)) (2*n p i)
  total : ∀ i, 2*(∑ p ∈ s, n p i) = d
  totalInf : 2*(∑ p ∈ s, inf p) = d
  support : ∀ p,
    (∃ i j, i ≠ j ∧ inf p + ∑ k, n p k = n p i + n p j) ∨
    (∃ i, inf p + ∑ k, n p k = n p i + inf p)

theorem disc_zero {x v : K} {a : Fin 8 → K} (ha : ∀ i, D (a i) = 0)
    (inj : Function.Injective a) (B : Plane D x v a) : disc D x v = 0 := by
  by_contra ne
  have bound := B.budget _ 4 (fun p => B.inf p + ∑ i, B.n p i) ne (by
    intro p
    rcases B.support p with ⟨i,j,h,eq⟩ | ⟨i,eq⟩
    · rw [eq]
      exact finite_bound (B.P p) (ha i) (ha j) (inj.ne h)
        ((B.P p).mono (B.ht p) (Nat.zero_le _)) (B.hx p) (B.hf p i) (B.hf p j)
    · rw [eq]
      exact infinity_bound (B.P p) (ha i) (B.ht p) (B.hx p) (B.hf p i))
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := B.s)] at bound
  have total : 2*(∑ i, ∑ p ∈ B.s, B.n p i) = 8*B.d := by
    rw [Finset.mul_sum]
    simp [B.total]
  have := B.totalInf
  have := B.pos
  omega

end Geometry017.Direct
end
end

/-! ### Four -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

structure Fibres (D : Derivation ℂ K K) (y : K) (s₀ : Finset K) extends System D where
  n : Pt → K → ℕ
  inf : Pt → ℕ
  ht : ∀ p, (P p).V (t p) (2*inf p)
  hy : ∀ p, (P p).V (t p*y) 0
  hf : ∀ p b, b ∈ s₀ → (P p).V (t p*(y-b)) (2*n p b)
  total : ∀ b ∈ s₀, 2*(∑ p ∈ s, n p b) = d
  totalInf : 2*(∑ p ∈ s, inf p) = d
  disjoint : ∀ p b c, b ∈ s₀ → c ∈ s₀ → n p b ≠ 0 → n p c ≠ 0 → b = c

theorem four {y : K} {S : Finset K} (hb : ∀ b ∈ S, D b = 0) (card : 4 ≤ S.card)
    (B : Fibres D y S) : D y = 0 := by
  classical
  by_contra ne
  have bound := B.budget _ 2 (fun p => (∑ b ∈ S, B.n p b) + B.inf p) ne (by
    intro p
    by_cases h : ∃ b ∈ S, B.n p b ≠ 0
    · obtain ⟨b,m,h⟩ := h
      have e : ∑ c ∈ S, B.n p c = B.n p b :=
        Finset.sum_eq_single_of_mem b m fun c mc neq =>
          Classical.byContradiction fun hc => neq (B.disjoint p c b mc m hc h)
      rw [e]
      simpa only [map_sub,hb b m,sub_zero] using oneJet (B.P p) (B.hf p b m) (B.ht p)
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact oneJet (B.P p) (i := 0) (B.hy p) (B.ht p))
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := B.s)] at bound
  have total : 2*(∑ b ∈ S, ∑ p ∈ B.s, B.n p b) = S.card*B.d := by
    rw [Finset.mul_sum,Finset.sum_congr rfl B.total]
    simp
  have := B.totalInf
  have := B.pos
  have := Nat.mul_le_mul_right B.d card
  omega

def Scaled (D : Derivation ℂ K K) (f : K) : Prop := ∃ c r, D c = 0 ∧ c ≠ 0 ∧ c*f = r^2

def FibreInput (D : Derivation ℂ K K) : Prop :=
  ∀ y : K, D y ≠ 0 → ∀ S : Finset K, (∀ b ∈ S, D b = 0) →
    (∀ b ∈ S, Scaled D (y-b)) → Nonempty (Fibres D y S)

lemma few (I : FibreInput D) {y : K} (dy : D y ≠ 0) (S : Finset K)
    (hb : ∀ b ∈ S, D b = 0) (sq : ∀ b ∈ S, Scaled D (y-b)) : S.card < 4 := by
  obtain ⟨B⟩ := I y dy S hb sq
  exact lt_of_not_ge (fun h => dy (four hb h B))
end Geometry017.Direct
end
end

/-! ### Reduction -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

lemma many (I : FibreInput D) (y : K) (b c r : Fin 8 → K)
    (hb : ∀ i, D (b i) = 0) (hc : ∀ i, D (c i) = 0)
    (ib : Function.Injective b) (ic : Function.Injective c)
    (eq : ∀ i, c i*(y-b i) = r i^2) : D y = 0 := by
  classical
  by_contra dy
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have small := few I dy (s.image b) (by
    intro v m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact hb i) (by
    intro v m
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact ⟨c i,r i,hc i,(Finset.mem_filter.mp h).2,eq i⟩)
  rw [Finset.card_image_of_injective s ib] at small
  by_cases e : ∃ i, c i = 0
  · obtain ⟨i,hi⟩ := e
    have sub : Finset.univ.erase i ⊆ s := by
      intro j h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k =>
        (Finset.mem_erase.mp h).1 (ic (k.trans hi.symm))⟩
    have h := Finset.card_le_card sub
    simp at h
    omega
  · have h : s = Finset.univ := by ext i; simp [s,show c i ≠ 0 from fun u => e ⟨i,u⟩]
    simp [h] at small

lemma fixed (I : FibreInput D) (x v : K) (a r : Fin 8 → K)
    (dx : D x = 0) (ha : ∀ i, D (a i) = 0) (ia : Function.Injective a)
    (eq : ∀ i, r i^2 = line x v (a i)) : D v = 0 := by
  classical
  by_contra dv
  let s := Finset.univ.image a
  let f := fun b : K => -((x-b)^2)
  have small := few I dv (s.image f) (by
    intro b m
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    simp [f,pow_two,Derivation.leibniz,dx,ha]) (by
    intro b m
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨1,r i,by simp,one_ne_zero,by rw [eq]; unfold line f; ring⟩)
  have h := Finset.card_le_mul_card_image (f := f) s 2 (by
    intro b m
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp m
    apply le_trans _ (Finset.card_le_two (a := u) (b := 2*x-u))
    apply Finset.card_le_card
    intro w hw
    have e := (Finset.mem_filter.mp hw).2
    simp only [f,neg_inj,sq_eq_sq_iff_eq_or_eq_neg] at e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases e with e | e
    · left; linear_combination -e
    · right; linear_combination -e)
  have card : s.card = 8 := by simp [s,Finset.card_image_of_injective _ ia]
  omega
end Geometry017.Direct
end
end

/-! ### DirectAxis -/

section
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
end
end

/-! ### General -/

section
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

end Geometry017.Direct
end
end

/-! ### Orders -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

/-- Divisor facts needed from a proper curve with a regular vector field.
Orders at zero are ignored. -/
structure Orders (D : Derivation ℂ K K) where
  Pt : Type
  ord : K → Pt →₀ ℤ
  mul : ∀ {f g}, f ≠ 0 → g ≠ 0 → ∀ p, ord (f*g) p = ord f p + ord g p
  sub : ∀ {f g}, f ≠ 0 → g ≠ 0 → f-g ≠ 0 → ∀ p, min (ord f p) (ord g p) ≤ ord (f-g) p
  neg : ∀ f p, ord (-f) p = ord f p
  const : ∀ {f}, D f = 0 → f ≠ 0 → ∀ p, ord f p = 0
  regular : ∀ {f}, f ≠ 0 → D f ≠ 0 → ∀ p, 0 ≤ ord f p →
    max 0 (ord f p - 1) ≤ ord (D f) p
  degree : ∀ f, f ≠ 0 → ∑ p ∈ (ord f).support, ord f p = 0
  pole : ∀ f, D f ≠ 0 → ∃ p, ord f p < 0

namespace Orders
variable (R : Orders D)
def place (p : R.Pt) : Place D where
  V f n := f ≠ 0 → (n:ℤ) ≤ R.ord f p
  mono := by intro f i j h l e; exact le_trans (by exact_mod_cast l) (h e)
  mul := by
    intro f g i j h k e
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp e
    rw [R.mul u v,Nat.cast_add]
    exact add_le_add (h u) (k v)
  sub := by
    intro f g i h k e
    by_cases u : f = 0
    · subst f
      rw [zero_sub,R.neg]
      exact k (by intro t; simp [t] at e)
    by_cases v : g = 0
    · subst g; rw [sub_zero]; exact h u
    exact (le_min (h u) (k v)).trans (R.sub u v e p)
  constant := by intro f h e; simp [R.const h e]
  diff := by
    intro f n h e
    have u : f ≠ 0 := by intro t; simp [t] at e
    have j := h u
    push_cast at j
    have k := R.regular u e p (by omega)
    omega

lemma ord_pow {f : K} (hf : f ≠ 0) (k : ℕ) (p : R.Pt) :
    R.ord (f^k) p = (k:ℤ)*R.ord f p := by
  induction k with
  | zero => simp [R.const (D.map_one_eq_zero) one_ne_zero]
  | succ k ih => rw [pow_succ,R.mul (pow_ne_zero _ hf) hf,ih]; push_cast; ring

lemma degree_on {f : K} (hf : f ≠ 0) {s : Finset R.Pt} (h : (R.ord f).support ⊆ s) :
    ∑ p ∈ s, R.ord f p = 0 := by
  rw [← Finset.sum_subset h (f := fun p => R.ord f p) (by
    intro p _ hp; simpa using hp)]
  exact R.degree f hf

lemma budget (t : R.Pt → K) (nt : ∀ p, t p ≠ 0) (s : Finset R.Pt)
    (outside : ∀ p ∉ s, R.ord (t p) p = 0)
    (d : ℕ) (deg : ∑ p ∈ s, R.ord (t p) p = (d:ℤ))
    (f : K) (k : ℕ) (n : R.Pt → ℕ) (hf : f ≠ 0)
    (h : ∀ p, (R.place p).V (t p ^ k*f) (n p)) :
    ∑ p ∈ s, n p ≤ k*d := by
  classical
  let u := s ∪ (R.ord f).support
  have sub : s ⊆ u := Finset.subset_union_left
  have a : ∑ p ∈ u, R.ord (t p) p = (d:ℤ) := by
    rw [← Finset.sum_subset sub (f := fun p => R.ord (t p) p) (fun p _ => outside p),deg]
  have b := R.degree_on hf (s := u) Finset.subset_union_right
  have c : (∑ p ∈ u, (n p:ℤ)) ≤ ∑ p ∈ u, ((k:ℤ)*R.ord (t p) p + R.ord f p) := by
    apply Finset.sum_le_sum
    intro p _
    have z := h p (mul_ne_zero (pow_ne_zero k (nt p)) hf)
    rw [R.mul (pow_ne_zero k (nt p)) hf,R.ord_pow (nt p)] at z
    exact z
  rw [Finset.sum_add_distrib,← Finset.mul_sum,a,b,add_zero] at c
  exact (Finset.sum_le_sum_of_subset sub).trans (by exact_mod_cast c)
end Orders
end Geometry017.Direct
end
end

/-! ### Series -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

structure Series (R : Orders D) (S : Finset K) where
  t : R.Pt → K
  nt : ∀ p, t p ≠ 0
  s : Finset R.Pt
  d : ℕ
  pos : 0 < d
  deg : ∑ p ∈ s, R.ord (t p) p = (d:ℤ)
  outside : ∀ p ∉ s, R.ord (t p) p = 0
  n : R.Pt → K → ℕ
  value : ∀ p f, f ∈ S → R.ord (t p*f) p = 2*(n p f:ℤ)
  base : ∀ p, ∃ f ∈ S, t p*f = 1
  total : ∀ f ∈ S, 2*(∑ p ∈ s, n p f) = d

namespace Orders
variable (R : Orders D)
lemma scaled_even {f : K} (hf : f ≠ 0) (sq : Scaled D f) (p : R.Pt) :
    ∃ z : ℤ, R.ord f p = 2*z := by
  obtain ⟨c,r,dc,nc,h⟩ := sq
  have nr : r ≠ 0 := fun e => mul_ne_zero nc hf (by rw [h,e]; simp)
  refine ⟨R.ord r p,?_⟩
  have k := R.mul nc hf p
  rw [h,R.ord_pow nr,R.const dc nc] at k
  push_cast at k
  omega

theorem build (S : Finset K) (one : (1:K) ∈ S)
    (nz : ∀ f ∈ S, f ≠ 0) (sq : ∀ f ∈ S, Scaled D f)
    (mov : ∃ f ∈ S, D f ≠ 0) : Nonempty (Series R S) := by
  classical
  choose u hu low using fun p : R.Pt =>
    Finset.exists_min_image S (fun f => R.ord f p) ⟨1,one⟩
  let t := fun p => (u p)⁻¹
  have nt (p) : t p ≠ 0 := inv_ne_zero (nz _ (hu p))
  have inv (p) : R.ord (t p) p + R.ord (u p) p = 0 := by
    rw [← R.mul (nt p) (nz _ (hu p))]
    simp [t,inv_mul_cancel₀ (nz _ (hu p)),R.const D.map_one_eq_zero one_ne_zero]
  have oneOrd (p) := R.const D.map_one_eq_zero one_ne_zero p
  have nn (p) : 0 ≤ R.ord (t p) p := by
    have := low p 1 one
    have := inv p
    have := oneOrd p
    omega
  let s := S.biUnion fun f => (R.ord f).support
  have sub (f) (hf : f ∈ S) : (R.ord f).support ⊆ s :=
    fun _ hp => Finset.mem_biUnion.mpr ⟨f,hf,hp⟩
  have out (p) (h : p ∉ s) : R.ord (t p) p = 0 := by
    have z : R.ord (u p) p = 0 := by
      by_contra e
      exact h (sub _ (hu p) (Finsupp.mem_support_iff.mpr e))
    have := inv p
    omega
  let d := (∑ p ∈ s, R.ord (t p) p).toNat
  have deg : ∑ p ∈ s, R.ord (t p) p = (d:ℤ) :=
    (Int.toNat_of_nonneg (Finset.sum_nonneg (fun p _ => nn p))).symm
  have pos : 0 < d := by
    obtain ⟨f,hf,df⟩ := mov
    obtain ⟨p,hp⟩ := R.pole f df
    have k := low p f hf
    have e := inv p
    have m : p ∈ s := sub f hf (Finsupp.mem_support_iff.mpr (ne_of_lt hp))
    have b := Finset.single_le_sum (f := fun q => R.ord (t q) q) (fun q _ => nn q) m
    omega
  let n := fun p f => (R.ord (t p*f) p).toNat / 2
  have val (p f) (h : f ∈ S) : R.ord (t p*f) p = 2*(n p f:ℤ) := by
    obtain ⟨z,hz⟩ := R.scaled_even (nz f h) (sq f h) p
    obtain ⟨w,hw⟩ := R.scaled_even (nz _ (hu p)) (sq _ (hu p)) p
    have := inv p
    have := low p f h
    unfold n
    rw [R.mul (nt p) (nz f h)]
    omega
  refine ⟨⟨t,nt,s,d,pos,deg,out,n,val,fun p =>
    ⟨u p,hu p,inv_mul_cancel₀ (nz _ (hu p))⟩,?_⟩⟩
  intro f hf
  have k : 2*(∑ p ∈ s, (n p f:ℤ)) = (d:ℤ) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ p ∈ s, (R.ord (t p) p + R.ord f p) :=
        Finset.sum_congr rfl (fun p _ => (val p f hf).symm.trans (R.mul (nt p) (nz f hf) p))
      _ = _ := by rw [Finset.sum_add_distrib,deg,R.degree_on (nz f hf) (sub f hf),add_zero]
  exact_mod_cast k
end Orders
end Geometry017.Direct
end
end

/-! ### Sections017 -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}
variable {R : Orders D} {S : Finset K}

def Series.sys (B : Series R S) : System D :=
  ⟨R.Pt,R.place,B.t,B.s,B.d,B.pos,R.budget B.t B.nt B.s B.outside B.d B.deg⟩

lemma Series.ok (B : Series R S) (p : R.Pt) {f : K} (m : f ∈ S) :
    (R.place p).V (B.t p*f) (2*B.n p f) := by
  intro _
  rw [B.value p f m]
  push_cast
  exact le_rfl

lemma Series.posV (B : Series R S) (p : R.Pt) {f : K} (m : f ∈ S) (h : B.n p f ≠ 0) :
    (R.place p).V (B.t p*f) 1 := (R.place p).mono (B.ok p m) (by omega)

lemma Series.noBase (B : Series R S) (p : R.Pt)
    (h : ∀ f ∈ S, (R.place p).V (B.t p*f) 1) : False := by
  obtain ⟨f,hf,e⟩ := B.base p
  have q := h f hf
  rw [e] at q
  have k := q one_ne_zero
  simp [R.const D.map_one_eq_zero one_ne_zero] at k

lemma unscale (P : Place D) {a f : K} {i : ℕ} (da : D a = 0) (na : a ≠ 0)
    (h : P.V (a*f) i) : P.V f i := by
  simpa only [inv_mul_cancel_left₀ na] using scale P (a := a⁻¹)
    (by simp [Derivation.leibniz_inv,da]) h

lemma plusV (P : Place D) {f g : K} {i : ℕ} (h : P.V f i) (k : P.V g i) :
    P.V (f+g) i := by
  have u := scale P (a := -1) (by simp) k
  simpa using P.sub h u

lemma sqScaled {f r : K} (e : r^2 = f) : Scaled D f :=
  ⟨1,r,by simp,one_ne_zero,by rw [one_mul,e]⟩

lemma oneScaled : Scaled D (1:K) := sqScaled (r := 1) (by simp)
end Geometry017.Direct
end
end

/-! ### Incidence -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}
variable {t x v a b : K} {i : ℕ} (P : Place D)
lemma pairV (da : D a = 0) (db : D b = 0) (ne : a ≠ b)
    (h : P.V (t*line x v a) i) (k : P.V (t*line x v b) i) :
    P.V (t*(2*x-a-b)) i := by
  apply unscale P (a := b-a) (by rw [map_sub,da,db,sub_self]) (sub_ne_zero.mpr ne.symm)
  convert P.sub h k using 1
  unfold line
  ring

lemma pairX [CharZero K] (da : D a = 0) (db : D b = 0) (ne : a ≠ b)
    (h : P.V (t*line x v a) i) (k : P.V (t*line x v b) i) (ht : P.V t i) :
    P.V (t*x) i := by
  apply unscale P (a := 2) (by rw [show (2:K) = 1+1 by ring,map_add];simp) two_ne_zero
  convert plusV P (pairV P da db ne h k) (scale P (a := a+b)
    (by rw [map_add,da,db,add_zero]) ht) using 1
  ring

lemma allV (da : D a = 0) (db : D b = 0) (h : P.V (t*line x v a) i)
    (ht : P.V t i) (hx : P.V (t*x) i) : P.V (t*line x v b) i := by
  have two : D 2 = 0 := by rw [show (2:K) = 1+1 by ring,map_add];simp
  have u := scale P (a := 2*(a-b)) (by simp [Derivation.leibniz,two,da,db]) hx
  have w := scale P (a := b^2-a^2) (by simp [pow_two,Derivation.leibniz,da,db]) ht
  convert plusV P (plusV P h u) w using 1
  unfold line
  ring

lemma pack (n : Fin 8 → ℕ) (m : ℕ)
    (pair : ∀ i j, i ≠ j → n i ≠ 0 → n j ≠ 0 →
      m = 0 ∧ ∀ k, k ≠ i → k ≠ j → n k = 0) :
    (∃ i j, i ≠ j ∧ m + ∑ k, n k = n i + n j) ∨ (∃ i, m + ∑ k, n k = n i + m) := by
  by_cases h : ∃ i, n i ≠ 0
  · obtain ⟨i,hi⟩ := h
    by_cases g : ∃ j, j ≠ i ∧ n j ≠ 0
    · obtain ⟨j,ne,hj⟩ := g
      obtain ⟨z,l⟩ := pair i j ne.symm hi hj
      refine Or.inl ⟨i,j,ne.symm,?_⟩
      have e : ∑ k, n k = ∑ k ∈ ({i,j} : Finset _), n k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        exact l k (by intro u; simp [u] at hk) (by intro u; simp [u] at hk)
      rw [z,e,zero_add,Finset.sum_pair ne.symm]
    · refine Or.inr ⟨i,?_⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne =>
        Classical.byContradiction fun e => g ⟨j,ne,e⟩),Nat.add_comm]
  · push Not at h
    exact Or.inr ⟨0,by simp [h]⟩
end Geometry017.Direct
end
end

/-! ### BuildFibres -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}

theorem Orders.fibres (R : Orders D) : FibreInput D := by
  classical
  intro y dy S hb sq
  have ny : y ≠ 0 := fun h => dy (by simp [h])
  let T := insert (1:K) (if S = ∅ then {y^2} else S.image (fun b => y-b))
  have casesT (f : K) : f ∈ T ↔ f = 1 ∨ (S = ∅ ∧ f = y^2) ∨ ∃ b ∈ S, y-b = f := by
    by_cases h : S = ∅ <;> simp [T,h]
  have one : (1:K) ∈ T := (casesT _).mpr (.inl rfl)
  have mem (b) (m : b ∈ S) : y-b ∈ T := (casesT _).mpr (.inr (.inr ⟨b,m,rfl⟩))
  have db (b) (m : b ∈ S) : D (y-b) ≠ 0 := by rw [map_sub,hb b m,sub_zero]; exact dy
  have mov : ∃ f ∈ T, D f ≠ 0 := by
    rcases S.eq_empty_or_nonempty with h|⟨b,m⟩
    · exact ⟨y^2,(casesT _).mpr (.inr (.inl ⟨h,rfl⟩)),fun e => dy (dr_zero e)⟩
    exact ⟨_,mem b m,db b m⟩
  obtain ⟨B⟩ := R.build T one (by
    intro f h
    rcases (casesT f).mp h with rfl|⟨_,rfl⟩|⟨b,m,rfl⟩
    · exact one_ne_zero
    · exact pow_ne_zero 2 ny
    · exact fun e => db b m (by rw [e,map_zero])) (by
    intro f h
    rcases (casesT f).mp h with rfl|⟨_,rfl⟩|⟨b,m,rfl⟩
    · exact oneScaled
    · exact sqScaled rfl
    · exact sq b m) mov
  have ht (p) : (R.place p).V (B.t p) (2*B.n p 1) := by simpa using B.ok p one
  have hy (p) : (R.place p).V (B.t p*y) 0 := by
    rcases S.eq_empty_or_nonempty with h|⟨b,m⟩
    · have k := B.ok p ((casesT (y^2)).mpr (.inr (.inl ⟨h,rfl⟩)))
      have u := k (mul_ne_zero (B.nt p) (pow_ne_zero 2 ny))
      have v := ht p (B.nt p)
      rw [R.mul (B.nt p) (pow_ne_zero 2 ny), R.ord_pow ny] at u
      push_cast at u
      intro _
      rw [R.mul (B.nt p) ny]
      omega
    · have e := plusV (R.place p) ((R.place p).mono (B.ok p (mem b m)) (Nat.zero_le _))
        (scale (R.place p) (hb b m) ((R.place p).mono (ht p) (Nat.zero_le _)))
      convert e using 1
      ring
  refine ⟨{ toSystem := B.sys, n := fun p b => B.n p (y-b), inf := fun p => B.n p 1,
            ht := ht, hy := hy, hf := fun p b m => B.ok p (mem b m),
            total := fun b m => B.total _ (mem b m), totalInf := B.total _ one,
            disjoint := ?_ }⟩
  intro p b c mb mc eb ec
  by_contra ne
  have h := B.posV p (mem b mb) eb
  have k := B.posV p (mem c mc) ec
  have t : (R.place p).V (B.t p) 1 := by
    apply unscale (R.place p) (a := c-b) (by rw [map_sub,hb c mc,hb b mb,sub_self])
      (sub_ne_zero.mpr (Ne.symm ne))
    convert (R.place p).sub h k using 1
    ring
  apply B.noBase p
  intro f mf
  rcases (casesT f).mp mf with rfl|⟨e,_⟩|⟨a,ma,rfl⟩
  · simpa using t
  · simp [e] at mb
  · convert plusV (R.place p) h (scale (R.place p) (a := b-a)
      (by rw [map_sub,hb b mb,hb a ma,sub_self]) t) using 1
    ring
end Geometry017.Direct
end
end

/-! ### BuildPlane -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}

theorem Orders.plane (R : Orders D) : PlaneInput D := by
  classical
  intro x v dx a r inj da eq nz
  let f := fun i => line x v (a i)
  let T := insert (1:K) (Finset.univ.image f)
  have casesT (g : K) : g ∈ T ↔ g = 1 ∨ ∃ i, f i = g := by simp [T]
  have one : (1:K) ∈ T := (casesT _).mpr (.inl rfl)
  have mem (i) : line x v (a i) ∈ T := (casesT _).mpr (.inr ⟨i,rfl⟩)
  have ne : a 0 ≠ a 1 := inj.ne (by decide)
  have mov : ∃ g ∈ T, D g ≠ 0 := by
    by_contra! h
    have h₀ := h _ (mem 0)
    have h₁ := h _ (mem 1)
    rw [dline D _ _ _ (da 0)] at h₀
    rw [dline D _ _ _ (da 1)] at h₁
    apply mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ne)) dx
    linear_combination h₁ - h₀
  obtain ⟨B⟩ := R.build T one (by
    intro g h
    rcases (casesT g).mp h with rfl|⟨i,rfl⟩
    · exact one_ne_zero
    exact nz i) (by
    intro g h
    rcases (casesT g).mp h with rfl|⟨i,rfl⟩
    · exact oneScaled
    exact sqScaled (eq i)) mov
  have ht (p) : (R.place p).V (B.t p) (2*B.n p 1) := by simpa using B.ok p one
  have hx (p) : (R.place p).V (B.t p*x) 0 :=
    pairX (R.place p) (da 0) (da 1) ne
      ((R.place p).mono (B.ok p (mem 0)) (Nat.zero_le _))
      ((R.place p).mono (B.ok p (mem 1)) (Nat.zero_le _))
      ((R.place p).mono (ht p) (Nat.zero_le _))
  refine ⟨{ toSystem := B.sys, n := fun p i => B.n p (f i), inf := fun p => B.n p 1,
            ht := ht, hx := hx, hf := fun p i => B.ok p (mem i),
            total := fun i => B.total _ (mem i), totalInf := B.total _ one,
            support := ?_ }⟩
  intro p
  apply pack
  intro i j hij hi hj
  have u := B.posV p (mem i) hi
  have w := B.posV p (mem j) hj
  have nt : ¬ (R.place p).V (B.t p) 1 := by
    intro t
    have y := pairX (R.place p) (da i) (da j) (inj.ne hij) u w t
    apply B.noBase p
    intro g h
    rcases (casesT g).mp h with rfl|⟨l,rfl⟩
    · simpa using t
    exact allV (R.place p) (da i) (da l) u t y
  constructor
  · by_contra e
    exact nt (by simpa using B.posV p one e)
  intro k ki kj
  by_contra ek
  have z := B.posV p (mem k) ek
  apply nt
  apply unscale (R.place p) (a := a k-a j) (by rw [map_sub,da,da,sub_self])
    (sub_ne_zero.mpr (inj.ne kj))
  convert (R.place p).sub (pairV (R.place p) (da i) (da j) (inj.ne hij) u w)
    (pairV (R.place p) (da i) (da k) (inj.ne (Ne.symm ki)) u z) using 1
  ring

theorem Orders.axis (R : Orders D) (nz : D ≠ 0) {m : ℕ} (hm : 8 ≤ m)
    (x v : K) (a r : Fin m → K) (ha : ∀ i, D (a i) = 0) (ia : Function.Injective a)
    (gen : IntermediateField.adjoin ℂ (Set.range r) = ⊤)
    (eq : ∀ i, r i^2 = (x-a i)^2 + v) : v = 0 :=
  axis_general nz R.fibres R.plane hm x v a r ha ia gen eq
end Geometry017.Direct
end
end
