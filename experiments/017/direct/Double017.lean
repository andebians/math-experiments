import Global017
import Branch017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField} {n : ℕ}

lemma double_derivative (sx : Sole p 2 x) (D : Derivation ℂ K K)
    (reg : ∀ f, inStalk C p f → inStalk C p (D f)) :
    (valAt p).atLeast (D x) (-3) := by
  have o : (valAt p).o x⁻¹ = 2 := by rw [LocalOrder.invO _ sx.nz,sx.ord];norm_num
  have h := (regular_iff p D _ (inv_ne_zero sx.nz) (by omega : 0 < (valAt p).o x⁻¹)).mp reg
  rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul] at h
  intro nd
  have u := h (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero sx.nz)) nd))
  rw [LocalOrder.neg,LocalOrder.product _ (pow_ne_zero 2 (inv_ne_zero sx.nz)) nd,
    ord_power (inv_ne_zero sx.nz)] at u
  omega

lemma derivative_away (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (big : 2 ≤ n) (sq : y^2 ∈ polynomials x) (q : Pt) (ne : q ≠ p)
    (D : Derivation ℂ K K) (reg : ∀ f, inStalk C q f → inStalk C q (D f)) :
    (valAt q).atLeast (D x) ((valAt q).o y) := by
  have u := sx.away q ne
  by_cases h : 0 < (valAt q).o y
  · obtain ⟨c,w⟩ := value_of_regular q u
    obtain ⟨e,k⟩ := branch_order sx sy m big sq q ne h w
    have d := (regular_iff q D _ (shift_nonzero sx.moving_two c)
      (by rw [e];decide)).mp reg
    rw [map_sub,show D (constants C c) = 0 from D.map_algebraMap c,sub_zero,e] at d
    rw [k]
    exact d
  have a := (actual_mem (smooth_dvr C) q _).mp (reg x ((actual_mem (smooth_dvr C) q _).mpr u))
  exact fun nz => (le_of_not_gt h).trans (a nz)

theorem two_forms (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (big : 5 ≤ n) (sq : y^2 ∈ polynomials x) (q : Pt) :
    RegDiff C q (y⁻¹ • KaehlerDifferential.D ℂ K x) ∧
    RegDiff C q (x • y⁻¹ • KaehlerDifferential.D ℂ K x) := by
  obtain ⟨t,nt,ot⟩ := (valAt q).param
  obtain ⟨D,dt,reg⟩ := parameter_derivation q nt ot
  rw [reg_iff_derivative q nt ot D dt,reg_iff_derivative q nt ot D dt,
    D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential.map_smul,
    D.liftKaehlerDifferential_comp_D,smul_eq_mul,smul_eq_mul,
    actual_mem (smooth_dvr C),actual_mem (smooth_dvr C)]
  simp only [D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential_comp_D,smul_eq_mul]
  by_cases h : q = p
  · subst q
    have a : (valAt p).atLeast (y⁻¹*D x) 2 := by
      intro nz
      have d := (mul_ne_zero_iff.mp nz).2
      rw [LocalOrder.product _ (inv_ne_zero sy.nz) d,LocalOrder.invO _ sy.nz,sy.ord]
      have := double_derivative sx D reg d
      omega
    exact ⟨fun z => le_trans (by decide : (0:ℤ) ≤ 2) (a z),
      (valAt p).mul (show (valAt p).atLeast x (-2) from fun _ => sx.ord.ge) a⟩
  have a : (valAt q).atLeast (y⁻¹*D x) 0 := by
    intro nz
    have d := (mul_ne_zero_iff.mp nz).2
    rw [LocalOrder.product _ (inv_ne_zero sy.nz) d,LocalOrder.invO _ sy.nz]
    have := derivative_away sx sy m (by omega) sq q h D reg d
    omega
  exact ⟨a,(valAt q).mul (sx.away q h) a⟩

theorem first_odd_le_three (g : genus C ≤ 1) (sx : Sole p 2 x) (sy : Sole p n y)
    (m : FirstOdd p n) : n ≤ 3 := by
  by_contra! h
  have big : 5 ≤ n := by have := m.1;omega
  obtain ⟨z,sz,sq⟩ := square_model sx sy m
  have both := two_forms sx sz m big sq
  have dx : KaehlerDifferential.D ℂ K x ≠ 0 := by
    obtain ⟨D,nd⟩ := derivation_exists C
    have o : 0 < (valAt p).o x⁻¹ := by rw [LocalOrder.invO _ sx.nz,sx.ord];norm_num
    have ne := positive_derivative p D nd (inv_ne_zero sx.nz) o
    intro e
    have v := D.liftKaehlerDifferential_comp_D x
    rw [e,map_zero] at v
    exact ne (by rw [Derivation.leibniz_inv,← v,smul_zero])
  obtain ⟨c,e⟩ := only_scalar_multiple C g (smul_ne_zero (inv_ne_zero sz.nz) dx)
    (fun q => (both q).1) x (fun q => (both q).2)
  exact sx.moving_two c e
end Geometry017.Direct
