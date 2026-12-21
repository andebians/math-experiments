import Mathlib
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField Matrix
namespace DistanceFields

def Line (t z : ℝ) : Prop := ∃ a b : ℚ, z = a + (b : ℝ)*t

theorem Line.in_field {t z : ℝ} (h : Line t z) (K : IntermediateField ℚ ℝ) (ht : t ∈ K) :
    z ∈ K := by
  obtain ⟨a,b,rfl⟩ := h
  exact K.add_mem (K.algebraMap_mem a) (K.mul_mem (K.algebraMap_mem b) ht)

theorem Line.add {t x y : ℝ} (hx : Line t x) (hy : Line t y) : Line t (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by push_cast; ring⟩

theorem Line.scale {t x : ℝ} (hx : Line t x) (r : ℚ) : Line t ((r : ℝ)*x) := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨r*a,r*b,by push_cast; ring⟩

/-- A rank-one moment triple in a rational pencil forces a quadratic field. -/
theorem moments {t s w : ℝ} (hs : Irrational s) (hw : w ≠ 0)
    (h₀ : Line t w) (h₁ : Line t (w*s)) (h₂ : Line t (w*s^2)) :
    IsIntegral ℚ s ∧ Module.finrank ℚ ↥(ℚ⟮s⟯) ≤ 2 ∧ t ∈ ℚ⟮s⟯ := by
  obtain ⟨a,b,ha⟩ := h₀
  obtain ⟨c,d,hc⟩ := h₁
  obtain ⟨e,f,he⟩ := h₂
  have den : (d : ℝ) - b*s ≠ 0 := by
    intro h
    by_cases hb : (b : ℝ) = 0
    · have hd : (d : ℝ) = 0 := by simpa [hb] using h
      rw [hb,zero_mul,add_zero] at ha
      rw [hd,zero_mul,add_zero] at hc
      apply hs
      exact ⟨c/a, by push_cast; rw [← ha, div_eq_iff hw]; rw [← hc, mul_comm]⟩
    · apply hs
      exact ⟨d/b, by push_cast; rw [div_eq_iff hb]; linarith⟩
  have det : a*d-b*c ≠ 0 := by
    have h : (↑(a*d-b*c) : ℝ) = w*((d:ℝ)-b*s) := by
      push_cast
      linear_combination -(d:ℝ)*ha + (b:ℝ)*hc
    exact_mod_cast (show (↑(a*d-b*c) : ℝ) ≠ 0 by rw [h]; exact mul_ne_zero hw den)
  let P : ℚ[X] := C (a*d-b*c)*X^2 + C (b*e-a*f)*X + C (c*f-d*e)
  have pn : P ≠ 0 := by
    intro h
    have hh := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hh
    norm_num at hh
    exact det hh
  have pe : aeval s P = 0 := by
    simp [P]
    apply mul_left_cancel₀ hw
    rw [mul_zero]
    linear_combination ((c:ℝ)*f-d*e)*ha + ((b:ℝ)*e-a*f)*hc + ((a:ℝ)*d-b*c)*he
  have hi : IsIntegral ℚ s := IsAlgebraic.isIntegral (show IsAlgebraic ℚ s from ⟨P,pn,pe⟩)
  refine ⟨hi,?_,?_⟩
  · rw [IntermediateField.adjoin.finrank hi, natDegree_le_iff_degree_le]
    apply (minpoly.degree_le_of_ne_zero ℚ s pn pe).trans
    rw [← natDegree_le_iff_degree_le]
    unfold P
    compute_degree!
  · let K := ℚ⟮s⟯
    have h : t = ((a:ℝ)*s-c)/((d:ℝ)-b*s) := by
      rw [eq_div_iff den]
      linear_combination s*ha - hc
    have hS := mem_adjoin_simple_self ℚ s
    rw [h]
    exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem a) hS) (K.algebraMap_mem c))
      (K.sub_mem (K.algebraMap_mem d) (K.mul_mem (K.algebraMap_mem b) hS))

end DistanceFields

namespace DistanceFields
variable {ι : Type} [Fintype ι] {t s : ℝ}

theorem Line.sub {x y : ℝ} (hx : Line t x) (hy : Line t y) : Line t (x-y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem rational (t : ℝ) (r : ℚ) : Line t r := ⟨r,0,by simp⟩

def liftQ (p : ι → ℚ) (i : ι) : ℝ := p i

theorem dotLine {v : ι → ℝ} (hv : ∀ i, Line t (v i)) (p : ι → ℚ) :
    Line t (liftQ p ⬝ᵥ v) := by
  apply Finset.sum_induction _ _ (fun _ _ => Line.add) ⟨0,0,by simp⟩
  exact fun i _ => (hv i).scale (p i)

theorem gramLine {G : Matrix ι ι ℝ} (hg : ∀ i j, Line t (G i j)) (p q : ι → ℚ) :
    Line t (liftQ p ⬝ᵥ G *ᵥ liftQ q) := by
  apply dotLine
  intro i
  rw [mulVec, dotProduct_comm]
  exact dotLine (hg i) q

/-- The positive Gram form turns the two affine pencils into three moments. -/
theorem gram_bound {G : Matrix ι ι ℝ} (pos : G.PosDef)
    (hg : ∀ i j, Line t (G i j)) (hs : Irrational s)
    (p q : ι → ℚ) (hq : liftQ q ≠ 0)
    (z : ι → ℝ) (hz : z = liftQ p + s • liftQ q)
    (hu : ∀ i, Line t ((G *ᵥ z) i))
    (hc : ∃ r : ℚ, z ⬝ᵥ G *ᵥ z = r) :
    IsIntegral ℚ s ∧ Module.finrank ℚ ↥(ℚ⟮s⟯) ≤ 2 ∧ t ∈ ℚ⟮s⟯ := by
  let w := liftQ q ⬝ᵥ G *ᵥ liftQ q
  have hw : 0 < w := by simpa [w] using pos.dotProduct_mulVec_pos hq
  apply moments hs hw.ne' (gramLine hg q q)
  · have h : w*s = liftQ q ⬝ᵥ G *ᵥ z - liftQ q ⬝ᵥ G *ᵥ liftQ p := by
      rw [hz, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      unfold w
      ring
    rw [h]
    exact (dotLine hu q).sub (gramLine hg q p)
  · have symm : Gᵀ = G := by simpa using pos.isHermitian.eq
    have swap : liftQ q ⬝ᵥ G *ᵥ liftQ p = liftQ p ⬝ᵥ G *ᵥ liftQ q := by
      rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
    have h : w*s^2 = z ⬝ᵥ G *ᵥ z - 2 * (liftQ p ⬝ᵥ G *ᵥ z) +
        liftQ p ⬝ᵥ G *ᵥ liftQ p := by
      simp only [hz,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
        dotProduct_add,dotProduct_smul,smul_eq_mul,swap,w]
      ring
    obtain ⟨r,hr⟩ := hc
    rw [h,hr]
    exact ((rational t r).sub (by simpa using (dotLine hu p).scale 2)).add (gramLine hg p p)

end DistanceFields

namespace DistanceFields
variable {ι : Type} [Fintype ι]

def Rat (x : ℝ) : Prop := ∃ a : ℚ, x = a

theorem Rat.line {x : ℝ} (hx : Rat x) (t : ℝ) : Line t x := by
  obtain ⟨a,rfl⟩ := hx
  exact rational _ _

theorem ratSum {f : ι → ℝ} (hf : ∀ i, Rat (f i)) : Rat (∑ i, f i) := by
  choose a ha using hf
  exact ⟨∑ i, a i, by simp [ha]⟩

theorem collapse {G : Matrix ι ι ℝ} {t : ℝ} {B : Set (ι → ℝ)}
    (hg : ∀ i j, Line t (G i j))
    (spanB : ∀ v : ι → ℝ, (∀ z ∈ B, ∀ w ∈ B, v ⬝ᵥ (z-w) = 0) → v = 0)
    (mixed : ∀ z ∈ B, ∀ w ∈ B, ∀ i, Rat ((G *ᵥ (z-w)) i))
    (rb : ∀ z ∈ B, ∀ i, Rat (z i)) : ∀ i j, Rat (G i j) := by
  intro i
  choose a b he using hg i
  by_cases rt : Rat t
  · obtain ⟨r,rfl⟩ := rt
    exact fun j => ⟨a j + b j*r, by push_cast; exact he j⟩
  have zero := spanB (liftQ b) (by
    intro z hz w hw
    have ratDot (c : ι → ℚ) : Rat (liftQ c ⬝ᵥ (z-w)) := by
      apply ratSum
      intro j
      obtain ⟨u,hu⟩ := rb z hz j
      obtain ⟨v,hv⟩ := rb w hw j
      exact ⟨c j*(u-v),by simp [liftQ,hu,hv]⟩
    obtain ⟨u,hu⟩ := ratDot a
    obtain ⟨v,hv⟩ := ratDot b
    obtain ⟨c,hc⟩ := mixed z hz w hw i
    have eq : (c:ℝ) = u + (v:ℝ)*t := by
      rw [← hc,← hu,← hv]
      simp only [mulVec, dotProduct, he, liftQ, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    by_contra hn
    rw [hv] at hn
    exact rt ⟨(c-u)/v,by push_cast; rw [eq_div_iff hn]; linarith⟩)
  intro j
  have h : (b j:ℝ) = 0 := congrFun zero j
  exact ⟨a j,by rw [he,h]; ring⟩

def sq (G : Matrix ι ι ℝ) (x y : ι → ℝ) := (x-y) ⬝ᵥ G *ᵥ (x-y)
def distances (G : Matrix ι ι ℝ) (S : Set (ι → ℝ)) : Set ℝ :=
  {d | ∃ x ∈ S, ∃ y ∈ S, d = sq G x y}

theorem containment (G : Matrix ι ι ℝ) (S : Set (ι → ℝ)) (K : IntermediateField ℚ ℝ)
    (hg : ∀ i j, G i j ∈ K) (hs : ∀ z ∈ S, ∀ i, z i ∈ K) :
    IntermediateField.adjoin ℚ (distances G S) ≤ K := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have h (i) : (x-y) i ∈ K := K.sub_mem (hs x hx i) (hs y hy i)
  exact K.sum_mem fun i _ => K.mul_mem (h i)
    (K.sum_mem fun j _ => K.mul_mem (hg i j) (h j))

theorem small {L K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    (hk : Module.finrank ℚ K ≤ 2) (h : L ≤ K) :
    FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ 2 := by
  have inj : Function.Injective (inclusion h).toLinearMap := inclusion_injective h
  exact ⟨FiniteDimensional.of_injective _ inj,
    (LinearMap.finrank_le_finrank_of_injective inj).trans hk⟩

/-- Normalised two-sided field theorem, including the rational degenerate case. -/
theorem normalized {t s : ℝ} {G : Matrix ι ι ℝ} {A B : Set (ι → ℝ)}
    (pos : G.PosDef) (hg : ∀ i j, Line t (G i j))
    (ha : ∀ x ∈ A, ∀ i, Rat (x i))
    (hb : ∀ z ∈ B, ∀ i, Line s (z i))
    (hu : ∀ z ∈ B, ∀ i, Line t ((G *ᵥ z) i))
    (hc : ∀ z ∈ B, Rat (z ⬝ᵥ G *ᵥ z))
    (spanB : ∀ v : ι → ℝ, (∀ z ∈ B, ∀ w ∈ B, v ⬝ᵥ (z-w) = 0) → v = 0)
    (mixed : ∀ z ∈ B, ∀ w ∈ B, ∀ i, Rat ((G *ᵥ (z-w)) i)) :
    let K := IntermediateField.adjoin ℚ (distances G (A ∪ B))
    FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ 2 := by
  dsimp only
  by_cases rb : ∀ z ∈ B, ∀ i, Rat (z i)
  · let K : IntermediateField ℚ ℝ := ⊥
    have mem : ∀ x, Rat x → x ∈ K := by
      rintro _ ⟨a,rfl⟩
      exact K.algebraMap_mem a
    apply small (K:=K) (by simp [K])
    apply containment
    · exact fun i j => mem _ (collapse hg spanB mixed rb i j)
    · rintro x (hx|hx) i
      · exact mem _ (ha x hx i)
      · exact mem _ (rb x hx i)
  push Not at rb
  obtain ⟨z,hz,i,hi⟩ := rb
  choose p q he using hb z hz
  have irr : Irrational s := by
    rintro ⟨r,hr⟩
    exact hi ⟨p i + q i*r, by push_cast; rw [he,hr]⟩
  have hq : liftQ q ≠ 0 := by
    intro h
    have hh : (q i:ℝ) = 0 := congrFun h i
    exact hi ⟨p i,by rw [he,hh]; ring⟩
  have hz' : z = liftQ p + s • liftQ q := by
    funext j
    simp [liftQ, he j, mul_comm]
  obtain ⟨hint,hk,ht⟩ := gram_bound pos hg irr p q hq z hz' (hu z hz) (hc z hz)
  let := IntermediateField.adjoin.finiteDimensional hint
  apply small hk
  apply containment
  · exact fun j k => (hg j k).in_field _ ht
  · rintro x (hx|hx) j
    · exact ((ha x hx j).line t).in_field _ ht
    · exact (hb x hx j).in_field _ (mem_adjoin_simple_self ℚ s)
end DistanceFields

namespace DistanceFields
variable {ι : Type} [Fintype ι]

/-- A quadratic is stored as its constant, half the negative linear coefficient,
    and a symmetric matrix. -/
structure Form (ι : Type) where
  c : ℝ
  b : ι → ℝ
  M : Matrix ι ι ℝ
  symm : Mᵀ = M

def evalQ (x : ι → ℚ) (F : Form ι) : ℝ :=
  F.c + liftQ x ⬝ᵥ F.M *ᵥ liftQ x - 2 * (liftQ x ⬝ᵥ F.b)

/-- After adjoining one rational evaluation point, every coefficient
    functional lies in the rational span of the evaluation functionals. -/
def DefectOne (S : Set (ι → ℚ)) : Prop :=
  ∃ x : ι → ℚ, let W := Submodule.span ℚ (evalQ '' (insert x S))
               (∀ i j, (fun F : Form ι => F.M i j) ∈ W) ∧
               (∀ i, (fun F : Form ι => F.b i) ∈ W)

theorem interpolate {S : Set (ι → ℚ)} (h : DefectOne S)
    (F : Form ι) (v : ∀ x ∈ S, Rat (evalQ x F)) :
    ∃ t : ℝ, (∀ i j, Line t (F.M i j)) ∧ (∀ i, Line t (F.b i)) := by
  obtain ⟨x,hM,hb⟩ := h
  let t := evalQ x F
  have allL : ∀ f ∈ Submodule.span ℚ (evalQ '' (insert x S)), Line t (f F) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨y,hy,rfl⟩ := h
      rcases hy with rfl | hy
      · exact ⟨0,1,by simp [t]⟩
      · exact (v y hy).line t
    | zero => exact ⟨0,0,by simp⟩
    | add a b _ _ ha hb => exact ha.add hb
    | smul r f _ hf => simpa [Rat.smul_def] using hf.scale r
  exact ⟨t,fun i j => allL _ (hM i j),fun i => allL _ (hb i)⟩

def dualPoint (H : Form ι) (y : ι → ℚ) := H.M *ᵥ liftQ y - H.b

/-- Two rational quadratic interpolation certificates suffice. Coordinates
    are relative to a basis and its dual. -/
theorem two_sided {A B : Set (ι → ℚ)} (F H : Form ι)
    (pos : F.M.PosDef) (ra : DefectOne A) (rb : DefectOne B)
    (va : ∀ x ∈ A, Rat (evalQ x F)) (vb : ∀ y ∈ B, Rat (evalQ y H))
    (dual : ∀ y ∈ B, F.M *ᵥ dualPoint H y = F.b + liftQ y)
    (norm : ∀ y ∈ B, dualPoint H y ⬝ᵥ F.M *ᵥ dualPoint H y = evalQ y H)
    (spanB : ∀ v : ι → ℝ, (∀ y ∈ B, ∀ w ∈ B,
        v ⬝ᵥ (dualPoint H y - dualPoint H w) = 0) → v = 0) :
    let K := IntermediateField.adjoin ℚ
      (distances F.M ((liftQ '' A) ∪ (dualPoint H '' B)))
    FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ 2 := by
  obtain ⟨t,gt,bt⟩ := interpolate ra F va
  obtain ⟨s,gs,bs⟩ := interpolate rb H vb
  apply normalized (s:=s) pos gt
  · rintro _ ⟨x,_,rfl⟩ i
    exact ⟨x i,rfl⟩
  · rintro _ ⟨y,_,rfl⟩ i
    unfold dualPoint
    rw [Pi.sub_apply]
    apply Line.sub _ (bs i)
    rw [mulVec,dotProduct_comm]
    exact dotLine (gs i) y
  · rintro _ ⟨y,hy,rfl⟩ i
    rw [dual _ hy]
    exact (bt i).add (rational t (y i))
  · rintro _ ⟨y,hy,rfl⟩
    rw [norm _ hy]
    exact vb y hy
  · exact fun v hv => spanB v fun y hy w hw => hv _ ⟨y,hy,rfl⟩ _ ⟨w,hw,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨w,hw,rfl⟩ i
    rw [mulVec_sub, dual _ hy, dual _ hw]
    exact ⟨y i-w i, by simp [liftQ]⟩

end DistanceFields

namespace Hexagons
def A : Fin 6 → ℤ × ℤ := ![(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
def B : Fin 6 → ℤ × ℤ := ![(3,1),(0,2),(-3,1),(-3,-1),(0,-2),(3,-1)]
def dot (p q : ℤ × ℤ) : ℤ := p.1*q.1+3*p.2*q.2
def point (a : ℝ) (p : ℤ × ℤ) : ℝ × ℝ := (a*p.1/2,a*p.2*Real.sqrt 3/2)
def d2 (x y : ℝ × ℝ) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2
def R : ℝ := Real.sqrt ((169+Real.sqrt 9361)/2)
def U : ℝ := 40/R

theorem data :
    (∀ i, dot (A i) (A i) = 4) ∧ (∀ j, dot (B j) (B j) = 12) ∧
    (∀ i j, dot (A i) (B j) = 6 ∨ dot (A i) (B j) = 0 ∨ dot (A i) (B j) = -6) ∧
    (∀ i j, i ≠ j → dot (A i) (A j) ≠ 4 ∧ dot (B i) (B j) ≠ 12) := by
  decide +kernel

theorem formula (p q : ℤ × ℤ) (a b : ℝ) :
    d2 (point a p) (point b q) =
    (a^2*dot p p+b^2*dot q q-2*a*b*dot p q)/4 := by
  simp only [d2,point,dot]
  push_cast
  linear_combination ((a*(p.2:ℝ)-b*(q.2:ℝ))^2/4)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem radii :
    R^2 = (169+Real.sqrt 9361)/2 ∧ U^2 = (169-Real.sqrt 9361)/6 ∧ R*U=40 := by
  have h : R^2 = (169+Real.sqrt 9361)/2 := Real.sq_sqrt (by positivity)
  have hp : R ≠ 0 := by unfold R; positivity
  refine ⟨h,?_,by unfold U; field_simp⟩
  unfold U
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hp),h]
  linear_combination (1/12:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9361)

theorem cross (i j : Fin 6) :
    let d := d2 (point R (A i)) (point U (B j))
    d = 7^2 ∨ d = 13^2 ∨ d = 17^2 := by
  dsimp only
  rw [formula,data.1 i,data.2.1 j,radii.1,radii.2.1,mul_assoc (2:ℝ) R U,radii.2.2]
  rcases data.2.2.1 i j with h|h|h
  · left; rw [h]; push_cast; ring
  · right; left; rw [h]; push_cast; ring
  · right; right; rw [h]; push_cast; ring

theorem root : Irrational (Real.sqrt 9361) := by
  have h : ¬ IsSquare (9361:ℕ) := by
    rintro ⟨m,hm⟩
    by_cases h : m ≤ 96
    · nlinarith
    · nlinarith
  simpa using (irrational_sqrt_natCast_iff.mpr h)

theorem inner (p q : ℤ × ℤ) (a : ℝ) (irr : Irrational (a^2))
    (h : dot p p = dot q q) (hn : dot p q ≠ dot q q) :
    Irrational (d2 (point a p) (point a q)) := by
  rw [formula,h]
  have hq : ((dot q q : ℚ) - dot p q)/2 ≠ 0 := by
    exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)) (by norm_num)
  convert irr.ratCast_mul hq using 1
  push_cast
  ring

theorem internal (i j : Fin 6) (hne : i ≠ j) :
    Irrational (d2 (point R (A i)) (point R (A j))) ∧
    Irrational (d2 (point U (B i)) (point U (B j))) := by
  obtain ⟨ha,hb⟩ := data.2.2.2 i j hne
  constructor
  · apply inner
    · rw [radii.1]
      simpa using (root.ratCast_add 169).div_ratCast (q:=2) (by norm_num)
    · rw [data.1 i,data.1 j]
    · rwa [data.1 j]
  · apply inner
    · rw [radii.2.1]
      simpa [sub_eq_add_neg] using (root.neg.ratCast_add 169).div_ratCast (q:=6) (by norm_num)
    · rw [data.2.1 i,data.2.1 j]
    · rwa [data.2.1 j]
end Hexagons


namespace DistanceFields
/-- If specialization at one rational u forces all functionals to vanish on W,
    the whole simple field lies in W. No integrality assumption is needed. -/
theorem specialization {t : ℝ} (u : ℚ) (W : Submodule ℚ ℝ) [FiniteDimensional ℚ W]
    (one : (1:ℝ) ∈ W)
    (kill : ∀ L : ℝ →ₗ[ℚ] ℚ, (∀ v ∈ W, L (t*v) = u * L v) → ∀ v ∈ W, L v = 0) :
    FiniteDimensional ℚ ↥(ℚ⟮t⟯) ∧ Module.finrank ℚ ↥(ℚ⟮t⟯) ≤ Module.finrank ℚ W := by
  let f := LinearMap.mulLeft ℚ (t-(u:ℝ))
  have le : W ≤ W.map f := by
    intro v hv
    by_contra hn
    obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    apply hL
    refine kill L (fun x hx => ?_) v hv
    have h : L ((t-(u:ℝ))*x) = 0 := hker (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [sub_mul,← Rat.smul_def, map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    exact h
  have eq := Submodule.eq_of_le_of_finrank_le le (Submodule.finrank_map_le f W)
  have stable : ∀ v ∈ W, t*v ∈ W := by
    intro v hv
    have h : (t-(u:ℝ))*v ∈ W := by
      rw [eq]
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    simpa [sub_mul,Rat.smul_def] using W.add_mem h (W.smul_mem u hv)
  have all : ∀ x ∈ ℚ⟮t⟯, ∀ v ∈ W, x*v ∈ W := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.mp h]; exact stable
    | algebraMap a => exact fun v hv => W.smul_mem a hv
    | add x y _ _ hx hy =>
      intro v hv
      rw [add_mul]
      exact W.add_mem (hx v hv) (hy v hv)
    | mul x y _ _ hx hy =>
      intro v hv
      rw [mul_assoc]
      exact hx _ (hy v hv)
    | inv x _ hx =>
      intro v hv
      by_cases h : x = 0
      · simp [h]
      let g : W →ₗ[ℚ] W :=
        (LinearMap.mulLeft ℚ x |>.comp W.subtype).codRestrict W (fun z => hx _ z.property)
      have inj : Function.Injective g := by
        intro a b hab
        exact Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val hab))
      obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨v,hv⟩
      have hz' : x * z.val = v := congrArg Subtype.val hz
      rw [← hz', inv_mul_cancel_left₀ h]
      exact z.property
  have sub : (ℚ⟮t⟯).toSubalgebra.toSubmodule ≤ W := by
    intro x hx
    simpa using all x hx 1 one
  exact ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective sub),
    Submodule.finrank_mono sub⟩
end DistanceFields

namespace Hexagons
/-- Each of the three cross-values occurs for exactly twelve of the 36 pairs. -/
theorem count :
    (Finset.univ.filter fun ij : Fin 6 × Fin 6 => dot (A ij.1) (B ij.2) = 6).card = 12 ∧
    (Finset.univ.filter fun ij : Fin 6 × Fin 6 => dot (A ij.1) (B ij.2) = 0).card = 12 ∧
    (Finset.univ.filter fun ij : Fin 6 × Fin 6 => dot (A ij.1) (B ij.2) = -6).card = 12 := by
  decide +kernel
end Hexagons
