import Geometry017
import Kernel017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory

abbrev ClosedPt (C : Model) := {p : C.left // IsClosed ({p} : Set C.left)}

variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField
local instance scalarField : Algebra ℂ K := (constants C).toAlgebra
local instance zeroChar : CharZero K := charZero_of_injective_ringHom (constants C).injective

def inStalk (p : ClosedPt C) (f : K) : Prop :=
  ∃ a : C.left.presheaf.stalk p.val,
    (C.left.presheaf.stalkSpecializes (genericPoint_specializes p.val)) a = f

structure Divisors where
  atPoint : ClosedPt C → LocalOrder K
  nonempty : Nonempty (ClosedPt C)
  compat : ∀ p f, inStalk C p f ↔ (atPoint p).atLeast f 0
  residue : ∀ p f, inStalk C p f → ∃ c : ℂ, (atPoint p).atLeast (f - constants C c) 1
  principal : K → ClosedPt C →₀ ℤ
  value : ∀ f p, principal f p = (atPoint p).o f
  degree : ∀ f, f ≠ 0 → ∑ p ∈ (principal f).support, principal f p = 0

structure VectorField where
  D : Derivation ℂ K K
  nz : D ≠ 0
  preserves : ∀ p f, inStalk C p f → inStalk C p (D f)

variable {C}
lemma scalar_stalk (p : ClosedPt C) (c : ℂ) : inStalk C p (constants C c) := by
  let s := (C.hom.appLE ⊤ ⊤ le_top) ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  have m : p.val ∈ (⊤ : C.left.Opens) := by simp
  exact ⟨C.left.presheaf.germ ⊤ p.val m s,
    C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) s⟩

lemma Divisors.scalars (A : Divisors C) (p : ClosedPt C) (c : ℂ) (nc : c ≠ 0) :
    (A.atPoint p).o (constants C c) = 0 := by
  have e := (map_ne_zero_iff _ (constants C).injective).mpr nc
  have h := (A.compat p _).mp (scalar_stalk p c) e
  have k := (A.compat p _).mp (scalar_stalk p c⁻¹)
  rw [map_inv₀] at k
  have u := k (inv_ne_zero e)
  rw [LocalOrder.invO _ e] at u
  omega

lemma Divisors.kernel (A : Divisors C) (V : VectorField C) (f : K) (df : V.D f = 0) :
    ∃ c, f = constants C c := by
  obtain ⟨p⟩ := A.nonempty
  let L := A.atPoint p
  have pr (g) (u : L.atLeast g 0) : L.atLeast (V.D g) 0 :=
    (A.compat p _).mp (V.preserves p g ((A.compat p _).mpr u))
  have res (g) (u : L.atLeast g 0) : ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1 :=
    A.residue p g ((A.compat p _).mpr u)
  have cn (n : ℕ) (hn : n ≠ 0) : L.o (n:K) = 0 := by
    simpa only [map_natCast] using A.scalars p (n:ℂ) (Nat.cast_ne_zero.mpr hn)
  have reg : L.atLeast f 0 := by
    intro nf
    by_contra! h
    apply L.no_positive V.nz pr res cn f⁻¹ (inv_ne_zero nf)
    · simp [Derivation.leibniz_inv,df]
    rw [L.invO nf]
    omega
  obtain ⟨c,hc⟩ := res f reg
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra ne
  apply L.no_positive V.nz pr res cn (f-algebraMap ℂ K c) ne
  · rw [map_sub,df,V.D.map_algebraMap,sub_zero]
  exact hc ne

lemma Divisors.pole (A : Divisors C) (V : VectorField C) (f : K) (df : V.D f ≠ 0) :
    ∃ p, A.principal f p < 0 := by
  by_contra! h
  obtain ⟨p⟩ := A.nonempty
  obtain ⟨c,hc⟩ := A.residue p f ((A.compat p f).mpr (fun _ => by rw [← A.value];exact h p))
  have dc : V.D (constants C c) = 0 := V.D.map_algebraMap c
  have ne : f - constants C c ≠ 0 := fun e => df (by rw [sub_eq_zero.mp e,dc])
  let g := f - constants C c
  have pos : 1 ≤ A.principal g p := by rw [A.value]; exact hc ne
  have nn (q) : 0 ≤ A.principal g q := by
    rw [A.value]
    by_cases z : c = 0
    · simp only [g,z,map_zero,sub_zero,← A.value]; exact h q
    have nf : f ≠ 0 := fun e => df (by rw [e,map_zero])
    exact le_trans (le_min (by rw [← A.value]; exact h q) (A.scalars q c z).ge)
      ((A.atPoint q).triangle nf ((map_ne_zero_iff _ (constants C).injective).mpr z) ne)
  have m : p ∈ (A.principal g).support := Finsupp.mem_support_iff.mpr (by omega)
  have u := Finset.single_le_sum (f := fun q => A.principal g q) (fun q _ => nn q) m
  rw [A.degree g ne] at u
  omega

def Divisors.orders (A : Divisors C) (V : VectorField C) : Orders V.D where
  Pt := ClosedPt C
  ord := A.principal
  mul := by
    intro f g h k p
    simp only [A.value,(A.atPoint p).product h k]
  sub := by
    intro f g h k e p
    simp only [A.value]
    exact (A.atPoint p).triangle h k e
  neg := by intro f p; rw [A.value,A.value,LocalOrder.neg]
  const := by
    intro f df nf p
    obtain ⟨c,rfl⟩ := A.kernel V f df
    rw [A.value]
    exact A.scalars _ _ (fun e => nf (by simp [e]))
  regular := by
    intro f nf df p
    rw [A.value,A.value]
    intro h
    let L := A.atPoint p
    have pr (g) (u : L.atLeast g 0) : L.atLeast (V.D g) 0 :=
      (A.compat p _).mp (V.preserves p g ((A.compat p _).mpr u))
    refine max_le (pr f (fun _ => h) df) ?_
    have k := L.lose_one pr (L.o f).toNat f (fun _ => (Int.toNat_of_nonneg h).le) df
    rw [Int.toNat_of_nonneg h] at k
    exact k
  degree := A.degree
  pole := A.pole V
end Geometry017.Direct
