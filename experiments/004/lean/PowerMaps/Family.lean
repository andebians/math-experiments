import PowerMaps.Q32
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NthRewrite

/-!
# The groups `G m` and `H m` of order `32 m²`

`Grp v m` is the semidirect product `A ⋊ Q32 v` with `A = ZMod m × ZMod m`, where
`q = (i, j1, j2, e)` acts on `A` by `(x1, x2) ↦ ((-1)^i x1, (-1)^(i+e) x2)`.  An element is a
triple `(x1, x2; q)` and `(a; q) (b; r) = (a + q • b; q r)`; this is the multiplication `mul` of
`code/family_a.py`.  `G m = Grp Variant.G m` and `H m = Grp Variant.H m`.

Main statements of this file (target T1):

* `Grp.pow_eq`: the power formula `(x1, x2; q) ^ n = (N_n(s1) x1, N_n(s2) x2; q ^ n)`, where
  `N_n(+1) = n` and `N_n(-1) = n % 2` (`Nc`);
* `Q32.pow_four` (in `PowerMaps.Q32`): `q ^ 4 = 1`;
* `Grp.pow_four_mul`: `x ^ (4 m) = 1`;
* `Grp.card_eq`, `Grp.natCard_eq`: the order is `32 m²`.
-/

namespace PowerMaps

open Q32

variable {v : Variant} {m : ℕ}

/-- The action of a sign on `ZMod m`, the sign being recorded as a Boolean:
`act true x = -x` and `act false x = x`. -/
def act (b : Bool) (x : ZMod m) : ZMod m := if b then -x else x

@[simp] theorem act_false (x : ZMod m) : act false x = x := rfl

@[simp] theorem act_true (x : ZMod m) : act true x = -x := rfl

@[simp] theorem act_zero (b : Bool) : act b (0 : ZMod m) = 0 := by cases b <;> simp

theorem act_add (b : Bool) (x y : ZMod m) : act b (x + y) = act b x + act b y := by
  cases b
  · rfl
  · simp only [act_true, neg_add]

theorem act_neg (b : Bool) (x : ZMod m) : act b (-x) = -act b x := by cases b <;> simp

theorem act_xor (b c : Bool) (x : ZMod m) : act (xor b c) x = act b (act c x) := by
  cases b <;> cases c <;> simp

/-- For odd `m`, an element of `ZMod m` equal to its negative is zero. -/
theorem eq_zero_of_neg_eq_self (hm : Odd m) {x : ZMod m} (h : -x = x) : x = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have h2 : x + x = 0 := by
    nth_rewrite 1 [← h]
    exact neg_add_cancel x
  have h3 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  have h4 : x = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (x + x)
      - ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) * x := by
    push_cast
    ring
  rw [h4, h2, h3]
  simp

/-- For odd `m`: a sign fixes `x` iff the sign is `+1` or `x = 0`. -/
theorem act_eq_self_iff (hm : Odd m) (b : Bool) (x : ZMod m) :
    act b x = x ↔ b = false ∨ x = 0 := by
  cases b
  · simp
  · simp only [act_true, Bool.true_eq_false, false_or]
    exact ⟨eq_zero_of_neg_eq_self hm, fun h => by rw [h, neg_zero]⟩

/-- The semidirect product `(ZMod m × ZMod m) ⋊ Q32 v`; the element `(x1, x2; q)`. -/
@[ext]
structure Grp (v : Variant) (m : ℕ) where
  /-- first coordinate of the `A`-part -/
  x1 : ZMod m
  /-- second coordinate of the `A`-part -/
  x2 : ZMod m
  /-- the `Q32 v`-part -/
  q : Q32 v

/-- `G m = (ZMod m × ZMod m) ⋊ Q_G`, of order `32 m²`; for `m = 3` this is
`SmallGroup(288,610)` of the SmallGroups library (identification by GAP, `gap/family_a_ids.g`,
outside this development; not checked in Lean). -/
abbrev G (m : ℕ) : Type := Grp Variant.G m

/-- `H m = (ZMod m × ZMod m) ⋊ Q_H`, of order `32 m²`; for `m = 3` this is
`SmallGroup(288,621)` of the SmallGroups library (identification by GAP, `gap/family_a_ids.g`,
outside this development; not checked in Lean). -/
abbrev H (m : ℕ) : Type := Grp Variant.H m

namespace Grp

instance : Mul (Grp v m) :=
  ⟨fun x y => ⟨x.x1 + act (neg₁ x.q) y.x1, x.x2 + act (neg₂ x.q) y.x2, x.q * y.q⟩⟩

instance : One (Grp v m) := ⟨⟨0, 0, 1⟩⟩

instance : Inv (Grp v m) :=
  ⟨fun x => ⟨act (neg₁ x.q) (-x.x1), act (neg₂ x.q) (-x.x2), x.q⁻¹⟩⟩

@[simp] theorem mul_x1 (x y : Grp v m) : (x * y).x1 = x.x1 + act (neg₁ x.q) y.x1 := rfl

@[simp] theorem mul_x2 (x y : Grp v m) : (x * y).x2 = x.x2 + act (neg₂ x.q) y.x2 := rfl

@[simp] theorem mul_q (x y : Grp v m) : (x * y).q = x.q * y.q := rfl

@[simp] theorem one_x1 : (1 : Grp v m).x1 = 0 := rfl

@[simp] theorem one_x2 : (1 : Grp v m).x2 = 0 := rfl

@[simp] theorem one_q : (1 : Grp v m).q = 1 := rfl

@[simp] theorem inv_x1 (x : Grp v m) : x⁻¹.x1 = act (neg₁ x.q) (-x.x1) := rfl

@[simp] theorem inv_x2 (x : Grp v m) : x⁻¹.x2 = act (neg₂ x.q) (-x.x2) := rfl

@[simp] theorem inv_q (x : Grp v m) : x⁻¹.q = x.q⁻¹ := rfl

instance : Group (Grp v m) where
  mul_assoc x y z := by
    refine Grp.ext ?_ ?_ ?_
    · simp only [mul_x1, mul_q, neg₁_mul, act_xor, act_add, add_assoc]
    · simp only [mul_x2, mul_q, neg₂_mul, act_xor, act_add, add_assoc]
    · simp only [mul_q, mul_assoc]
  one_mul x := by
    refine Grp.ext ?_ ?_ ?_
    · simp only [mul_x1, one_x1, one_q, neg₁_one, act_false, zero_add]
    · simp only [mul_x2, one_x2, one_q, neg₂_one, act_false, zero_add]
    · simp only [mul_q, one_q, one_mul]
  mul_one x := by
    refine Grp.ext ?_ ?_ ?_
    · simp only [mul_x1, one_x1, act_zero, add_zero]
    · simp only [mul_x2, one_x2, act_zero, add_zero]
    · simp only [mul_q, one_q, mul_one]
  inv_mul_cancel x := by
    refine Grp.ext ?_ ?_ ?_
    · simp only [mul_x1, inv_x1, inv_q, neg₁_inv, act_neg, neg_add_cancel, one_x1]
    · simp only [mul_x2, inv_x2, inv_q, neg₂_inv, act_neg, neg_add_cancel, one_x2]
    · simp only [mul_q, inv_q, inv_mul_cancel, one_q]

/-! ### Order -/

/-- The coordinate bijection with `ZMod m × ZMod m × Q32 v`. -/
def equivProd : Grp v m ≃ ZMod m × ZMod m × Q32 v where
  toFun x := (x.x1, x.x2, x.q)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero m] : Fintype (Grp v m) := Fintype.ofEquiv _ equivProd.symm

/-- `G m` and `H m` have order `32 m²` (`m ≥ 1`). -/
theorem card_eq [NeZero m] : Fintype.card (Grp v m) = 32 * m ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_prod, ZMod.card, Q32.card]
  ring

/-- The order `32 m²` as `Nat.card` (for `m = 0` both sides are `0`: the group is infinite). -/
theorem natCard_eq : Nat.card (Grp v m) = 32 * m ^ 2 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Q32.card]
  ring

/-! ### The power formula (T1) -/

/-- `N_n(s)` for a sign `s` recorded as a Boolean: `Nc false n = n` (sign `+1`) and
`Nc true n = n % 2` (sign `-1`).  It is the value of `1 + s + ⋯ + s^(n-1)`. -/
def Nc (b : Bool) (n : ℕ) : ℕ := if b then n % 2 else n

theorem Nc_succ_mul (b : Bool) (n : ℕ) (x : ZMod m) :
    ((Nc b n : ℕ) : ZMod m) * x + act (b && decide (n % 2 = 1)) x
      = ((Nc b (n + 1) : ℕ) : ZMod m) * x := by
  cases b
  · simp only [Nc, Bool.false_and, act_false, Bool.false_eq_true, if_false]
    push_cast
    ring
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      simp [Nc, h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [Nc, h, h']

/-- **Power formula.**  For `x = (x1, x2; q)` and `n : ℕ`,
`x ^ n = (N_n(s1) x1, N_n(s2) x2; q ^ n)`, where `s1, s2` are the signs by which `q` acts on the
two coordinates, `N_n(+1) = n` and `N_n(-1) = n % 2`. -/
theorem pow_eq (x : Grp v m) (n : ℕ) :
    x ^ n = ⟨(Nc (neg₁ x.q) n : ℕ) * x.x1, (Nc (neg₂ x.q) n : ℕ) * x.x2, x.q ^ n⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine Grp.ext ?_ ?_ ?_ <;> simp [Nc]
  | succ n ih =>
    rw [pow_succ, ih]
    refine Grp.ext ?_ ?_ ?_
    · simp only [mul_x1, neg₁_pow]
      exact Nc_succ_mul _ _ _
    · simp only [mul_x2, neg₂_pow]
      exact Nc_succ_mul _ _ _
    · simp only [mul_q, pow_succ]

theorem pow_x1 (x : Grp v m) (n : ℕ) : (x ^ n).x1 = (Nc (neg₁ x.q) n : ℕ) * x.x1 := by
  rw [pow_eq]

theorem pow_x2 (x : Grp v m) (n : ℕ) : (x ^ n).x2 = (Nc (neg₂ x.q) n : ℕ) * x.x2 := by
  rw [pow_eq]

theorem pow_q (x : Grp v m) (n : ℕ) : (x ^ n).q = x.q ^ n := by
  rw [pow_eq]

/-- `x ^ (4 m) = 1` for every `x`. -/
theorem pow_four_mul (x : Grp v m) : x ^ (4 * m) = 1 := by
  have h2 : (4 * m) % 2 = 0 := by omega
  have h0 : ((4 * m : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hN : ∀ b : Bool, ((Nc b (4 * m) : ℕ) : ZMod m) = 0 := by
    intro b
    cases b
    · simp [Nc]
    · simp [Nc, h2]
  rw [pow_eq]
  refine Grp.ext ?_ ?_ ?_
  · simp only [hN, zero_mul, one_x1]
  · simp only [hN, zero_mul, one_x2]
  · simp only [one_q]
    rw [pow_mul, Q32.pow_four, one_pow]

/-- Integer powers reduce to natural powers with exponent `t mod 4m`. -/
theorem zpow_eq_pow (hm : m ≠ 0) (x : Grp v m) (t : ℤ) :
    x ^ t = x ^ (t % ((4 * m : ℕ) : ℤ)).toNat := by
  have hpos : (0 : ℤ) < ((4 * m : ℕ) : ℤ) := by
    have : 0 < 4 * m := by omega
    exact_mod_cast this
  rw [zpow_eq_zpow_emod' t (pow_four_mul x), ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]

/-! ### Elements of order dividing `m`, and commutation with them -/

/-- For odd `m`, an element with `d ^ m = 1` lies in `A`. -/
theorem q_eq_one_of_pow_eq_one (hm : Odd m) {d : Grp v m} (h : d ^ m = 1) : d.q = 1 := by
  apply Q32.eq_one_of_pow_odd hm
  rw [← pow_q, h]
  rfl

/-- Elements of `A` satisfy `d ^ m = 1`. -/
theorem pow_eq_one_of_q_eq_one {d : Grp v m} (h : d.q = 1) : d ^ m = 1 := by
  rw [pow_eq]
  refine Grp.ext ?_ ?_ ?_
  · simp [h, Nc]
  · simp [h, Nc]
  · simp [h]

/-- `x` commutes with an element `d` of `A` iff the `Q`-part of `x` fixes `d`. -/
theorem commute_iff_of_q_eq_one {x d : Grp v m} (hd : d.q = 1) :
    Commute x d ↔ act (neg₁ x.q) d.x1 = d.x1 ∧ act (neg₂ x.q) d.x2 = d.x2 := by
  rw [commute_iff_eq, Grp.ext_iff]
  simp only [mul_x1, mul_x2, mul_q, hd, neg₁_one, neg₂_one, act_false, mul_one, one_mul, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    rw [add_comm d.x1] at h1
    rw [add_comm d.x2] at h2
    exact ⟨add_left_cancel h1, add_left_cancel h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨add_comm _ _, add_comm _ _⟩

end Grp

end PowerMaps
