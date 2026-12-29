import SpernerPowers.Definitions
import SpernerPowers.Recolour
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors

/-!
# Primary parts of a finite group and the reconstruction theorem

`Part G n` is the set of elements with `x ^ n = x`. For exponents `e i` that are congruent to `1`
modulo the `p i`-part and to `0` modulo the other parts of `N`, these are the elements of
`p i`-power order.
-/

namespace SpernerPowers

open Finset

/-- The elements fixed by the `n`-th power map. -/
def Part (G : Type*) [Group G] (n : ℕ) : Type _ := {x : G // x ^ n = x}

namespace Part

variable {G : Type*} [Group G] {n : ℕ}

instance : CoeOut (Part G n) G := ⟨Subtype.val⟩

instance [Finite G] : Finite (Part G n) := Subtype.finite

@[ext] theorem ext {x y : Part G n} (h : (x : G) = y) : x = y := Subtype.ext h

instance : MulAction ℕ (Part G n) where
  smul t x := ⟨(x : G) ^ t, by rw [← pow_mul, mul_comm, pow_mul, x.2]⟩
  one_smul x := Subtype.ext (pow_one _)
  mul_smul s t x := Subtype.ext (pow_mul' _ s t)

@[simp] theorem coe_smul (t : ℕ) (x : Part G n) : ((t • x : Part G n) : G) = (x : G) ^ t := rfl

end Part

/-- Exponents `e i` that project onto the `p i`-parts for elements of order dividing `N`. -/
structure IsSplitting {ι : Type*} [Fintype ι] (N : ℕ) (p e : ι → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  orth : ∀ i j, i ≠ j → N ∣ e i * e j
  sum : ∑ i, e i ≡ 1 [MOD N]
  dvd : ∀ i r, r.Prime → r ∣ N → r ≠ p i → r ∣ e i

section Splitting

variable {ι : Type*} [Fintype ι] {N : ℕ} {p e : ι → ℕ} (hs : IsSplitting N p e)
  {G : Type*} [Group G] (hG : ∀ x : G, x ^ N = 1)

include hG in
theorem pow_eq_of_modEq (x : G) {a b : ℕ} (h : a ≡ b [MOD N]) : x ^ a = x ^ b :=
  pow_eq_pow_iff_modEq.2 (h.of_dvd (orderOf_dvd_of_pow_eq_one (hG x)))

include hs hG in
theorem pow_orth (x : G) {i j : ι} (h : i ≠ j) : (x ^ e i) ^ e j = 1 := by
  obtain ⟨k, hk⟩ := hs.orth i j h
  rw [← pow_mul, hk, pow_mul, hG, one_pow]

include hs in
theorem idem (i : ι) : e i * e i ≡ e i [MOD N] := by
  classical
  have h1 : e i * ∑ j, e j ≡ e i * 1 [MOD N] := hs.sum.mul_left _
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_one] at h1
  have h2 : N ∣ ∑ j ∈ Finset.univ.erase i, e i * e j :=
    Finset.dvd_sum fun j hj => hs.orth i j (Finset.ne_of_mem_erase hj).symm
  have h3 := (Nat.modEq_zero_iff_dvd.2 h2).add_left (e i * e i)
  exact (h3.symm.trans h1)

include hs hG in
theorem pow_idem (x : G) (i : ι) : (x ^ e i) ^ e i = x ^ e i := by
  rw [← pow_mul]; exact pow_eq_of_modEq hG x (idem hs i)

include hs hG in
/-- An element is determined by its primary parts. -/
theorem eq_of_parts {x y : G} (h : ∀ i, x ^ e i = y ^ e i) : x = y := by
  classical
  have key : ∀ s : Finset ι, x ^ (∑ i ∈ s, e i) = y ^ (∑ i ∈ s, e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, pow_add, pow_add, h, ih]
  have := key Finset.univ
  rwa [pow_eq_of_modEq hG x hs.sum, pow_eq_of_modEq hG y hs.sum, pow_one, pow_one] at this

include hs hG in
/-- Pairwise commuting primary parts can be put together. -/
theorem exists_glue (y : ι → G) (hy : ∀ i, y i ^ e i = y i) (hc : ∀ i j, Commute (y i) (y j)) :
    ∃ z : G, ∀ i, z ^ e i = y i := by
  classical
  have key : ∀ s : Finset ι, ∃ z : G, (∀ i ∈ s, z ^ e i = y i) ∧ (∀ i ∉ s, z ^ e i = 1) ∧
      ∀ j, Commute (y j) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp, fun j => Commute.one_right _⟩
    | insert a s ha ih =>
      obtain ⟨z, h1, h2, h3⟩ := ih
      have hya : ∀ i, i ≠ a → y a ^ e i = 1 := fun i hi => by
        rw [← hy a]; exact pow_orth hs hG _ hi.symm
      refine ⟨y a * z, fun i hi => ?_, fun i hi => ?_, fun j => (hc j a).mul_right (h3 j)⟩
      · rw [(h3 a).mul_pow]
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · rw [hy, h2 _ ha, mul_one]
        · have : i ≠ a := fun h => ha (h ▸ hi')
          rw [hya i this, one_mul, h1 i hi']
      · rw [Finset.mem_insert, not_or] at hi
        rw [(h3 a).mul_pow, hya i hi.1, one_mul, h2 i hi.2]
  obtain ⟨z, h, -⟩ := key Finset.univ
  exact ⟨z, fun i => h i (Finset.mem_univ i)⟩

include hs hG in
theorem commute_iff_exists {i j : ι} (hij : i ≠ j) (x : Part G (e i)) (z : Part G (e j)) :
    Commute (x : G) z ↔ ∃ y : G, y ^ e i = x ∧ y ^ e j = z := by
  constructor
  · intro h
    refine ⟨x * z, ?_, ?_⟩
    · rw [h.mul_pow, x.2]
      have : (z : G) ^ e i = 1 := by rw [← z.2]; exact pow_orth hs hG _ hij.symm
      rw [this, mul_one]
    · rw [h.mul_pow, z.2]
      have : (x : G) ^ e j = 1 := by rw [← x.2]; exact pow_orth hs hG _ hij
      rw [this, one_mul]
  · rintro ⟨y, h1, h2⟩
    rw [← h1, ← h2]
    exact (Commute.refl y).pow_pow _ _

include hs hG in
theorem orderOf_part [Finite G] (i : ι) (x : Part G (e i)) : ∃ n, orderOf (x : G) = p i ^ n := by
  have h0 : orderOf (x : G) ≠ 0 := (orderOf_pos _).ne'
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd h0 fun {r} hr hrd => ?_⟩
  by_contra hne
  have hrN : r ∣ N := hrd.trans (orderOf_dvd_of_pow_eq_one (hG x))
  have h1 : r ∣ e i := hs.dvd i r hr hrN hne
  have h2 : e i ≡ 1 [MOD orderOf (x : G)] := pow_eq_pow_iff_modEq.1 (by rw [x.2, pow_one])
  have h3 := (h2.of_dvd hrd).symm.trans (Nat.modEq_zero_iff_dvd.2 h1)
  exact hr.one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h3))

include hs hG in
theorem isPrimarySystem_part [Finite G] (i : ι) :
    IsPrimarySystem (p i) (Part G (e i)) fun x => orderOf (x : G) where
  smul_eq_iff x s t := by
    rw [← pow_eq_pow_iff_modEq, ← Part.coe_smul, ← Part.coe_smul]
    exact ⟨congrArg _, fun h => Part.ext h⟩
  ord_pow := orderOf_part hs hG i

include hs hG in
/-- Powers prime to `p i` do not change which elements commute with an element of the `i`-th part. -/
theorem commute_unit_iff [Finite G] (i : ι) {u : ℕ} (hu : u.Coprime (p i)) (x : Part G (e i))
    (z : G) : Commute ((x : G) ^ u) z ↔ Commute (x : G) z := by
  refine ⟨fun hcm => ?_, fun hcm => hcm.pow_left u⟩
  have hsys := isPrimarySystem_part hs hG i
  obtain ⟨v, -, hv⟩ := hsys.exists_inv (hs.prime i) hu x
  have h5 : ((x : G) ^ u) ^ v = x := congrArg Subtype.val (hsys.inv_smul hv)
  rw [← h5]; exact hcm.pow_left v

end Splitting

theorem allPowerEquiv_of_nat {G H : Type*} [Group G] [Group H] [Finite G] (f : G ≃ H)
    (h : ∀ (t : ℕ) x, f (x ^ t) = f x ^ t) : AllPowerEquiv G H := by
  refine ⟨f, fun t x => ?_⟩
  have hx : 0 < orderOf x := orderOf_pos x
  have hy : f x ^ orderOf x = 1 := by
    have h1 : f 1 = 1 := by have := h 0 x; simpa using this
    rw [← h, pow_orderOf_eq_one, h1]
  have e1 : x ^ t = x ^ (t % orderOf x).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hx.ne')), zpow_mod_orderOf]
  have e2 : f x ^ t = f x ^ (t % orderOf x).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hx.ne'))]
    conv_lhs => rw [← Int.emod_add_mul_ediv t (orderOf x), zpow_add, zpow_mul, zpow_natCast, hy, one_zpow, mul_one]
  rw [e1, e2, h]

/-- **Assembly.** Bijections of the primary parts that respect all powers and the commutation
between different parts give a bijection of the groups that respects all powers. -/
theorem allPowerEquiv_of_parts {ι : Type*} [Fintype ι] {N : ℕ} {p e : ι → ℕ}
    (hs : IsSplitting N p e) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ^ N = 1) (hH : ∀ x : H, x ^ N = 1)
    (g : ∀ i, Part G (e i) ≃ Part H (e i)) (hg : ∀ i (t : ℕ) x, g i (t • x) = t • g i x)
    (hc : ∀ i j, i ≠ j → ∀ (x : Part G (e i)) (z : Part G (e j)),
      Commute (x : G) z ↔ Commute (g i x : H) (g j z)) : AllPowerEquiv G H := by
  classical
  let π : ∀ i, G → Part G (e i) := fun i x => ⟨x ^ e i, pow_idem hs hG x i⟩
  let π' : ∀ i, H → Part H (e i) := fun i x => ⟨x ^ e i, pow_idem hs hH x i⟩
  have h1 : ∀ x : G, ∃ y : H, ∀ i, y ^ e i = g i (π i x) := by
    intro x
    refine exists_glue hs hH (fun i => (g i (π i x) : H)) (fun i => (g i (π i x)).2) fun i j => ?_
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact (hc i j hij _ _).1 ((Commute.refl x).pow_pow _ _)
  have h2 : ∀ y : H, ∃ x : G, ∀ i, x ^ e i = (g i).symm (π' i y) := by
    intro y
    refine exists_glue hs hG (fun i => ((g i).symm (π' i y) : G)) (fun i => ((g i).symm (π' i y)).2) fun i j => ?_
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · refine (hc i j hij _ _).2 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (Commute.refl y).pow_pow _ _
  choose f hf using h1
  choose f' hf' using h2
  have hfπ : ∀ x i, π' i (f x) = g i (π i x) := fun x i => Part.ext (hf x i)
  have hfπ' : ∀ y i, π i (f' y) = (g i).symm (π' i y) := fun y i => Part.ext (hf' y i)
  let F : G ≃ H :=
    { toFun := f
      invFun := f'
      left_inv := fun x => eq_of_parts hs hG fun i => by
        rw [hf', hfπ, Equiv.symm_apply_apply]
      right_inv := fun y => eq_of_parts hs hH fun i => by
        rw [hf, hfπ', Equiv.apply_symm_apply] }
  refine allPowerEquiv_of_nat F fun t x => ?_
  change f (x ^ t) = f x ^ t
  refine eq_of_parts hs hH fun i => ?_
  have h3 : π i (x ^ t) = t • π i x := Part.ext (by
    change (x ^ t) ^ e i = (x ^ e i) ^ t
    rw [← pow_mul, ← pow_mul, mul_comm])
  rw [hf, h3, hg, Part.coe_smul, ← hf, ← pow_mul, ← pow_mul, mul_comm]

/-- **Reconstruction theorem.** Bijections of the primary parts that respect one map
`x ↦ x ^ (p i * w i)` each, with `w i` prime to `p i`, that preserve orders and the commutation
between different parts, imply all-power equivalence. -/
theorem reconstruction {ι : Type*} [Fintype ι] {N : ℕ} {p e : ι → ℕ}
    (hs : IsSplitting N p e) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ^ N = 1) (hH : ∀ x : H, x ^ N = 1)
    (w : ι → ℕ) (hw : ∀ i, (w i).Coprime (p i))
    (h : ∀ i, Part G (e i) ≃ Part H (e i))
    (hq : ∀ i x, h i ((p i * w i) • x) = (p i * w i) • h i x)
    (hord : ∀ i x, orderOf (h i x : H) = orderOf (x : G))
    (hc : ∀ i j, i ≠ j → ∀ (x : Part G (e i)) (z : Part G (e j)),
      Commute (x : G) z ↔ Commute (h i x : H) (h j z)) : AllPowerEquiv G H := by
  classical
  have key : ∀ i, ∃ g : Part G (e i) ≃ Part H (e i), (∀ (t : ℕ) x, g (t • x) = t • g x) ∧
      ∀ x j (_ : i ≠ j) (y : Part H (e j)), Commute (g x : H) y ↔ Commute (x : G) ((h j).symm y) := by
    intro i
    have := Fintype.ofFinite (Part G (e i))
    have := Fintype.ofFinite (Part H (e i))
    let cX : Part G (e i) → Set (Σ j, Part H (e j)) :=
      fun x => {a | i ≠ a.1 ∧ Commute (x : G) ((h a.1).symm a.2)}
    let cY : Part H (e i) → Set (Σ j, Part H (e j)) := fun y => {a | i ≠ a.1 ∧ Commute (y : H) a.2}
    obtain ⟨g, hg1, hg2⟩ := exists_recolour (hs.prime i) (hw i)
      (isPrimarySystem_part hs hG i) (isPrimarySystem_part hs hH i) (h i) (hq i) (hord i) cX cY
      (by
        intro x; ext ⟨j, y⟩
        refine and_congr_right fun hij => ?_
        have := hc i j hij x ((h j).symm y)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm)
      (by intro u x hu; ext ⟨j, y⟩; exact and_congr_right fun _ => commute_unit_iff hs hG i hu x _)
      (by intro u x hu; ext ⟨j, y⟩; exact and_congr_right fun _ => commute_unit_iff hs hH i hu x _)
    refine ⟨g, hg1, fun x j hij y => ?_⟩
    have := Set.ext_iff.1 (hg2 x) ⟨j, y⟩
    exact ⟨fun hcm => (this.1 ⟨hij, hcm⟩).2, fun hcm => (this.2 ⟨hij, hcm⟩).2⟩
  choose g hg1 hg2 using key
  refine allPowerEquiv_of_parts hs hG hH g hg1 fun i j hij x z => ?_
  -- replace `g i x` by the element with the same image under `h i`
  have a1 := hg2 j z i hij.symm (g i x)
  have a2 := hc i j hij ((h i).symm (g i x)) z
  have a3 := hg2 i x j hij (h j z)
  rw [Equiv.apply_symm_apply] at a2
  rw [Equiv.symm_apply_apply] at a3
  rw [← a3, ← a2]
  exact ⟨fun hcm => (a1.2 hcm.symm).symm, fun hcm => (a1.1 hcm.symm).symm⟩

end SpernerPowers
