import Mathlib.Data.Set.Card
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
namespace Geometry017
open scoped ComplexConjugate
-- Definitions from Experiment 008, CrossDist/Moebius.lean, in a separate namespace.
structure LineOrCircle where
  c₃ : ℝ
  c₀ : ℝ
  B : ℂ
  nondeg : c₃ * c₀ < Complex.normSq B

namespace LineOrCircle

variable (Γ : LineOrCircle)

/-- The points of the line or circle. -/
def carrier : Set ℂ :=
  {ζ | Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ = 0}

/-- The reflection in the line, respectively the inversion in the circle (with the junk value
`0 / 0 = 0` at the centre of a circle). -/
noncomputable def sigma (ζ : ℂ) : ℂ :=
  -(Γ.B * conj ζ + Γ.c₀) / (Γ.c₃ * conj ζ + conj Γ.B)

/-- The centre of the circle (meaningful if `c₃ ≠ 0`). -/
noncomputable def centre : ℂ := -Γ.B / Γ.c₃

/-- Definition 1.1 of the note: the set `A` is *adapted* to the line `Γ` if all its points
outside `Γ` belong to two pairs of mirror images, and to the circle `Γ` if all its points outside
`Γ` are the centre or belong to one pair of inverse points. -/
def Adapted (A : Set ℂ) : Prop :=
  (Γ.c₃ = 0 ∧ ∃ p q : ℂ, A \ Γ.carrier ⊆ {p, Γ.sigma p, q, Γ.sigma q}) ∨
  (Γ.c₃ ≠ 0 ∧ ∃ p : ℂ, p ≠ Γ.centre ∧ A \ Γ.carrier ⊆ {Γ.centre, p, Γ.sigma p})
end LineOrCircle

variable {K : Type} [Field K] {n : ℕ}
def Lift (u v r : Fin n → K) (x y : K) : Prop :=
  ∀ i, r i ^ 2 = (x - u i)^2 + (y - v i)^2

def Signed (u r : Fin n → K) : Prop :=
  ∃ t : K, ∃ e : Fin n → K, (∀ i, e i = 1 ∨ e i = -1) ∧
    ∀ i, r i = e i * (t - u i)

theorem signed_iff (u r : Fin n → K) :
    Signed u r ↔ ∃ t, Lift u (fun _ => 0) r t 0 := by
  constructor
  · rintro ⟨t,e,he,hr⟩
    refine ⟨t, fun i => ?_⟩
    rcases he i with h | h
    · simp [hr i, h]
    · simp [hr i, h]
      ring
  · rintro ⟨t,ht⟩
    have h : ∀ i, ∃ s : K, (s = 1 ∨ s = -1) ∧ r i = s * (t - u i) := by
      intro i
      have hi : r i ^ 2 = (t - u i)^2 := by simpa using ht i
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    choose e he hr using h
    exact ⟨t,e,he,hr⟩

def area (u v : Fin n → K) (i j k : Fin n) : K :=
  (u j - u i)*(v k - v i) - (u k - u i)*(v j - v i)

theorem lift_unique [CharZero K] {u v r : Fin n → K} {x y s t : K}
    {i j k : Fin n} (ha : area u v i j k ≠ 0)
    (h : Lift u v r x y) (g : Lift u v r s t) : x = s ∧ y = t := by
  have d (l : Fin n) : (x-s)*(u l-u i) + (y-t)*(v l-v i) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination h l - g l - h i + g i
  constructor
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ ha
    unfold area
    linear_combination (v k-v i)*d j - (v j-v i)*d k
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ ha
    unfold area
    linear_combination (u j-u i)*d k - (u k-u i)*d j

variable [CharZero K] {u r : Fin n → K} {i j : Fin n}

theorem axis_unique (ha : u i ≠ u j) {x q t p : K}
    (h : ∀ l, r l ^ 2 = (x-u l)^2 + q) (g : ∀ l, r l ^ 2 = (t-u l)^2 + p) :
    x = t ∧ q = p := by
  have e : x = t := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination h i - g i - h j + g j
  subst t
  exact ⟨rfl, add_left_cancel ((h i).symm.trans (g i))⟩

theorem signed_iff_zero (ha : u i ≠ u j) {x q : K}
    (h : ∀ l, r l ^ 2 = (x-u l)^2 + q) : Signed u r ↔ q = 0 := by
  rw [signed_iff]
  constructor
  · rintro ⟨t,ht⟩
    exact (axis_unique (t := t) (p := 0) ha h (fun l => by simpa using ht l)).2
  · intro eq
    exact ⟨x, fun l => by simpa [eq] using h l⟩

def line (u : Fin n → K) (b : Fin n → Bool) : Set (Fin n → K) :=
  Set.range (fun t : K => fun l => (if b l then (1 : K) else -1) * (t-u l))

omit [CharZero K] in
theorem signed_iff_line : Signed u r ↔ ∃ b, r ∈ line u b := by
  constructor
  · rintro ⟨t,e,he,hr⟩
    classical
    refine ⟨fun l => decide (e l = 1), t, funext fun l => ?_⟩
    rcases he l with h | h
    · simp [hr l, h]
    · by_cases hn : (-1 : K) = 1 <;> simp [hr l, h, hn]
  · rintro ⟨b,t,rfl⟩
    exact ⟨t, fun l => if b l then 1 else -1, fun l => by cases h : b l <;> simp [h], fun _ => rfl⟩

theorem line_injective (ha : u i ≠ u j) : Function.Injective (line u) := by
  intro b c eq
  funext l
  let x := u l + 1
  let v (d : Fin n → Bool) (t : K) := fun k => (if d k then (1 : K) else -1) * (t-u k)
  have hv (d : Fin n → Bool) (t : K) (k : Fin n) : v d t k ^ 2 = (t-u k)^2 + 0 := by
    unfold v
    split <;> ring
  have mem : v b x ∈ line u c := eq ▸ (show v b x ∈ line u b from ⟨x,rfl⟩)
  obtain ⟨t, ht⟩ := mem
  change v c t = v b x at ht
  have e := (axis_unique (r := v c t) ha (hv c t) (by rw [ht]; exact hv b x)).1
  subst t
  have z := congrFun ht l
  have hn : (1 : K) ≠ -1 := by
    intro h
    exact two_ne_zero (α := K) (by linear_combination h)
  cases hb : b l <;> cases hc : c l <;> simp [v, x, hb, hc, hn, Ne.symm hn] at z ⊢

theorem line_count (ha : u i ≠ u j) : (Set.range (line u)).ncard = 2^n := by
  rw [Set.ncard_range_of_injective (line_injective ha)]
  simp [Nat.card_eq_fintype_card]

end Geometry017
end

