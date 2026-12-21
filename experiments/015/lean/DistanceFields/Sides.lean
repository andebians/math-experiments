import DistanceFields.Quadric
import DistanceFields.Defect
import DistanceFields.Dense
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section
open Matrix IntermediateField
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The two families of points of the converse construction -/

/-- The point of the first set with rational coordinate vector `ξ`: coordinates `u_i ξ_i`. -/
def ptA (u : ι → ℝ) (ξ : ι → ℚ) : ι → ℝ := fun i => u i * ξ i

/-- The point of the second set with rational coordinate vector `y`: coordinates `y_i / u_i`. -/
def ptB (u : ι → ℝ) (y : ι → ℚ) : ι → ℝ := fun i => y i / u i

/-- Rational points of the ellipsoid `∑_{i ∈ P} ξ_i² / ρ_i = 1`, times the grid `{0,1,2}` in the
other coordinates. -/
def ellQ (P : Finset ι) (ρ : ι → ℚ) : Set (ι → ℚ) :=
  {ξ | ∑ i ∈ P, ξ i ^ 2 / ρ i = 1 ∧ ∀ i ∉ P, ξ i = 0 ∨ ξ i = 1 ∨ ξ i = 2}

/-- The sign box `(±1)` in the coordinates of `P`, times the grid `{0,1,2}` in the others. -/
def boxQ (P : Finset ι) : Set (ι → ℚ) :=
  {y | (∀ i ∈ P, y i = 1 ∨ y i = -1) ∧ ∀ i ∉ P, y i = 0 ∨ y i = 1 ∨ y i = 2}

theorem ptA_injective (u : ι → ℝ) (hu : ∀ i, u i ≠ 0) : Function.Injective (ptA u) := by
  intro ξ ξ' h
  funext i
  have := congrFun h i
  simp only [ptA] at this
  exact_mod_cast mul_left_cancel₀ (hu i) this

theorem ptB_injective (u : ι → ℝ) (hu : ∀ i, u i ≠ 0) : Function.Injective (ptB u) := by
  intro y y' h
  funext i
  have := congrFun h i
  simp only [ptB] at this
  have h2 := (div_left_inj' (hu i)).mp this
  exact_mod_cast h2

theorem boxQ_finite (P : Finset ι) : (boxQ P).Finite := by
  have h : (Set.univ.pi fun _ : ι => ({-1, 0, 1, 2} : Set ℚ)).Finite :=
    Set.Finite.pi fun _ => by simp
  apply h.subset
  intro y hy i _
  by_cases hi : i ∈ P
  · rcases hy.1 i hi with h | h <;> simp [h]
  · rcases hy.2 i hi with h | h | h <;> simp [h]

/-- The equation of the ellipsoid cylinder. -/
def ellEq (P : Finset ι) (w : ι → ℝ) : (ι → ℝ) → ℝ := fun x => ∑ i ∈ P, x i ^ 2 / w i - 1

theorem ellEq_mem (P : Finset ι) (w : ι → ℝ) : ellEq P w ∈ quadFun ι := by
  have h : ellEq P w = ∑ i ∈ P, (1 / w i) • (fun x : ι → ℝ => x i ^ 2) - fun _ => (1 : ℝ) := by
    funext x
    simp only [ellEq, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl; intros; ring
  rw [h]
  exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (sq_mem_quad i)) one_mem_quad

/-- **The first set.** A finite set of rational points of the ellipsoid cylinder, containing a
prescribed finite set, whose image spans affinely and has defect exactly one. -/
theorem sideA (P : Finset ι) (i₁ : ι) (hi₁ : i₁ ∈ P) (ρ : ι → ℚ) (hρ : ∀ i ∈ P, 0 < ρ i)
    (u : ι → ℝ) (hu : ∀ i, 0 < u i) (hu1 : ∀ i ∉ P, u i = 1)
    (T : Set (ι → ℚ)) (hT : T.Finite) (hTE : T ⊆ ellQ P ρ) (hTne : T.Nonempty) :
    ∃ X : Set (ι → ℚ), T ⊆ X ∧ X ⊆ ellQ P ρ ∧ X.Finite ∧ affineSpan ℝ (ptA u '' X) = ⊤ ∧
      defect (ptA u '' X) = 1 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).ne'
  set S : Set (ι → ℝ) := ptA u '' ellQ P ρ with hS
  set w : ι → ℝ := fun i => u i ^ 2 * ρ i with hw
  have hwpos : ∀ i ∈ P, 0 < w i := fun i hi => by
    have : (0 : ℝ) < ρ i := by exact_mod_cast hρ i hi
    have := hu i
    simp only [hw]; positivity
  obtain ⟨ξ₀, hξ₀⟩ := hTne
  have hξ₀E := hTE hξ₀
  -- the vanishing space of `S`
  have hV : ∀ f ∈ vanishing S, ∃ c : ℝ, ∀ x, f x = c * ellEq P w x := by
    intro f hf
    apply ell_real P i₁ hi₁ w hwpos hf.1
    intro x hx hgrid
    set z : ι → ℚ := fun i => if x i = 1 then 1 else if x i = 2 then 2 else 0 with hz
    have hzgrid : ∀ i, z i = 0 ∨ z i = 1 ∨ z i = 2 := by
      intro i
      simp only [hz]
      split_ifs <;> simp
    have hxz : ∀ i ∉ P, x i = (z i : ℝ) := by
      intro i hi
      simp only [hz]
      rcases hgrid i hi with h | h | h <;> simp [h]
    have hcont : Continuous fun v : ι → ℝ => f fun i => u i * v i :=
      (quad_continuous hf.1).comp (by fun_prop)
    have key := ell_dense P ρ hρ ξ₀ hξ₀E.1 z (fun v => f fun i => u i * v i) hcont (by
      intro ξ h1 h2
      apply hf.2
      exact ⟨ξ, ⟨h1, fun i hi => by rw [h2 i hi]; exact hzgrid i⟩, rfl⟩)
      (fun i => x i / u i) (by
        rw [← hx]
        apply Finset.sum_congr rfl
        intro i hi
        have := hu0 i
        have : (ρ i : ℝ) ≠ 0 := by exact_mod_cast (hρ i hi).ne'
        simp only [hw]
        field_simp) (by
        intro i hi
        rw [hu1 i hi, div_one]; exact hxz i hi)
    have hx' : (fun i => u i * (x i / u i)) = x := by
      funext i; have := hu0 i; field_simp
    simpa [hx'] using key
  have hq0 : ellEq P w ∈ vanishing S := by
    refine ⟨ellEq_mem P w, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have h1 : ∑ i ∈ P, (ptA u ξ) i ^ 2 / w i = ((∑ i ∈ P, ξ i ^ 2 / ρ i : ℚ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      have := hu0 i
      have : (ρ i : ℝ) ≠ 0 := by exact_mod_cast (hρ i hi).ne'
      simp only [ptA, hw]
      field_simp
    simp only [ellEq, h1, hξ.1]
    norm_num
  have hq0ne : ellEq P w ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [ellEq] at this
  -- a finite subset with the same vanishing space
  obtain ⟨S₀, h1, h2, h3, h4⟩ := exists_finite_vanishing_eq S (ptA u '' T) (hT.image _)
    (Set.image_mono hTE)
  refine ⟨{ξ | ξ ∈ ellQ P ρ ∧ ptA u ξ ∈ S₀}, ?_, fun ξ h => h.1, ?_, ?_⟩
  · exact fun ξ hξ => ⟨hTE hξ, h1 ⟨ξ, hξ, rfl⟩⟩
  · exact (h3.preimage (ptA_injective u hu0).injOn).subset fun ξ h => h.2
  have himg : ptA u '' {ξ | ξ ∈ ellQ P ρ ∧ ptA u ξ ∈ S₀} = S₀ := by
    ext x
    constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact hξ.2
    · intro hx
      obtain ⟨ξ, hξ, rfl⟩ := h2 hx
      exact ⟨ξ, ⟨hξ, hx⟩, rfl⟩
  rw [himg]
  constructor
  · -- affine span
    apply affineSpan_eq_top_of_affFun
    intro f hf hf0
    have hfv : f ∈ vanishing S := by rw [← h4]; exact ⟨aff_le_quad hf, hf0⟩
    obtain ⟨c, hc⟩ := hV f hfv
    obtain ⟨c', b, hb⟩ := aff_form hf
    have e1 : f (Pi.single i₁ 1) + f (Pi.single i₁ (-1)) - 2 * f 0 = 0 := by
      have hneg : (Pi.single i₁ (-1) : ι → ℝ) = -Pi.single i₁ 1 := by
        funext l; by_cases h : l = i₁ <;> simp [Pi.single_apply, h]
      rw [hb, hb, hb, hneg]
      simp only [dotProduct_neg, dotProduct_zero]
      ring
    have e2 : ∀ t : ℝ, ellEq P w (Pi.single i₁ t) = t ^ 2 / w i₁ - 1 := by
      intro t
      simp only [ellEq]
      rw [Finset.sum_eq_single_of_mem i₁ hi₁]
      · simp
      · intro l _ hl; simp [Pi.single_apply, hl]
    have e3 : ellEq P w 0 = -1 := by simp [ellEq]
    rw [hc, hc, hc, e2, e2, e3] at e1
    have hw1 := (hwpos i₁ hi₁).ne'
    have hc0 : c = 0 := by
      field_simp at e1
      have : c * 4 = 0 := by linarith
      linarith
    funext x
    rw [hc, hc0]; simp
  · -- defect
    unfold defect
    rw [h4]
    apply le_antisymm
    · apply finrank_le_one (⟨ellEq P w, hq0⟩ : vanishing S)
      intro g
      obtain ⟨c, hc⟩ := hV g.1 g.2
      refine ⟨c, Subtype.ext ?_⟩
      funext x
      simp [hc]
    · apply Module.finrank_pos_iff_exists_ne_zero.mpr
      exact ⟨⟨ellEq P w, hq0⟩, fun h => hq0ne (congrArg Subtype.val h)⟩

/-- **The second set.** A finite subset of the box whose image spans affinely and has any
prescribed defect between the number of sign coordinates and the largest possible value. -/
theorem sideB (P : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 < u i) (hu1 : ∀ i ∉ P, u i = 1) (δ : ℕ)
    (h1 : P.card ≤ δ) (h2 : δ + Fintype.card ι + 1 ≤ Module.finrank ℝ (quadFun ι)) :
    ∃ Y : Set (ι → ℚ), Y ⊆ boxQ P ∧ Y.Finite ∧ affineSpan ℝ (ptB u '' Y) = ⊤ ∧
      defect (ptB u '' Y) = δ := by
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).ne'
  set B₁ : Set (ι → ℝ) := ptB u '' boxQ P with hB₁
  have hfin : B₁.Finite := (boxQ_finite P).image _
  -- the defect of the whole box
  have hdef : defect B₁ ≤ P.card := by
    let g : P → (ι → ℝ) → ℝ := fun i x => x i ^ 2 - (1 / u i) ^ 2
    have hle : vanishing B₁ ≤ Submodule.span ℝ (Set.range g) := by
      intro f hf
      obtain ⟨m, hm⟩ := box_real P (fun i => 1 / u i) (fun i _ => one_div_ne_zero (hu0 i)) hf.1 (by
        intro x hxP hxZ
        apply hf.2
        refine ⟨fun i => if i ∈ P then (if x i = 1 / u i then 1 else -1)
          else (if x i = 1 then 1 else if x i = 2 then 2 else 0), ⟨?_, ?_⟩, ?_⟩
        · intro i hi
          simp only [if_pos hi]
          split_ifs <;> simp
        · intro i hi
          simp only [if_neg hi]
          split_ifs <;> simp
        · funext i
          simp only [ptB]
          by_cases hi : i ∈ P
          · simp only [if_pos hi]
            rcases hxP i hi with h | h
            · simp [h]
            · have hne : ¬ x i = 1 / u i := by
                rw [h]; intro h'
                have : (1 / u i) = 0 := by linarith
                exact one_div_ne_zero (hu0 i) this
              rw [if_neg hne, h]; push_cast; ring
          · simp only [if_neg hi, hu1 i hi, div_one]
            rcases hxZ i hi with h | h | h <;> simp [h])
      have hf' : f = ∑ i : P, m i • g i := by
        funext x
        rw [hm x, Finset.sum_apply, ← Finset.sum_coe_sort P]
        rfl
      rw [hf']
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : Module.Finite ℝ (Submodule.span ℝ (Set.range g)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
    calc defect B₁ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) :=
          Submodule.finrank_mono hle
      _ ≤ Fintype.card P := finrank_range_le_card g
      _ = P.card := Fintype.card_coe P
  -- the box spans
  have hspan : affineSpan ℝ B₁ = ⊤ := by
    apply affineSpan_eq_top_of_affFun
    intro f hf hf0
    obtain ⟨c, b, hb⟩ := aff_form hf
    set y₀ : ι → ℚ := fun i => if i ∈ P then -1 else 0 with hy₀
    have hy₀B : y₀ ∈ boxQ P := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp [hy₀, hi]
    have hyB : ∀ i, Function.update y₀ i 1 ∈ boxQ P := by
      intro i
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · by_cases h : l = i
        · subst h; simp
        · simp [Function.update_of_ne h, hy₀, hl]
      · by_cases h : l = i
        · subst h; simp
        · simp [Function.update_of_ne h, hy₀, hl]
    have hbz : ∀ i, b i = 0 := by
      intro i
      have e0 := hf0 _ ⟨y₀, hy₀B, rfl⟩
      have e1 := hf0 _ ⟨_, hyB i, rfl⟩
      have hpt : ptB u (Function.update y₀ i 1) =
          ptB u y₀ + Pi.single i ((1 - (y₀ i : ℝ)) / u i) := by
        funext l
        by_cases h : l = i
        · subst h; simp [ptB]; ring
        · simp [ptB, Function.update_of_ne h, Pi.single_apply, h]
      rw [hb, hpt, dotProduct_add, dotProduct_single] at e1
      rw [hb] at e0
      have h3 : b i * ((1 - (y₀ i : ℝ)) / u i) = 0 := by linarith
      have h4 : (1 - (y₀ i : ℝ)) / u i ≠ 0 := by
        apply div_ne_zero _ (hu0 i)
        by_cases hi : i ∈ P <;> simp [hy₀, hi]
      exact (mul_eq_zero.mp h3).resolve_right h4
    have hb0 : b = 0 := funext hbz
    have e0 := hf0 _ ⟨y₀, hy₀B, rfl⟩
    rw [hb, hb0, zero_dotProduct, add_zero] at e0
    funext x
    rw [hb, hb0, e0]; simp
  -- thinning
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_card_affineSpan B₁ hspan
  have hT4 := finrank_quadFun_le T
  obtain ⟨S', hS1, hS2, hS3⟩ := exists_defect_eq B₁ (↑T) hfin hT1 δ (hdef.trans h1) (by omega)
  refine ⟨{y | y ∈ boxQ P ∧ ptB u y ∈ S'}, fun y h => h.1, (boxQ_finite P).subset fun y h => h.1,
    ?_⟩
  have himg : ptB u '' {y | y ∈ boxQ P ∧ ptB u y ∈ S'} = S' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hS2 hx
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  rw [himg]
  exact ⟨top_le_iff.mp (hT2 ▸ affineSpan_mono ℝ hS1), hS3⟩

/-! ## The field of distances -/

theorem rat_mem (F : IntermediateField ℚ ℝ) (q : ℚ) : (q : ℝ) ∈ F := by
  simpa using F.algebraMap_mem q

/-- If the squares `u_i²` lie in `F` and the squared cross-distances are rational, all squared distances
of the two families lie in `F`. -/
theorem distField_le (F : IntermediateField ℚ ℝ) (u : ι → ℝ) (hu : ∀ i, u i ≠ 0)
    (huF : ∀ i, u i ^ 2 ∈ F) (X Y : Set (ι → ℚ))
    (hc : ∀ ξ ∈ X, ∀ y ∈ Y, ∃ q : ℚ, sqDist (ptA u ξ) (ptB u y) = q) :
    distField (ptA u '' X) (ptB u '' Y) ≤ F := by
  have hAA : ∀ ξ ξ' : ι → ℚ, sqDist (ptA u ξ) (ptA u ξ') ∈ F := by
    intro ξ ξ'
    have h : sqDist (ptA u ξ) (ptA u ξ') = ∑ i, u i ^ 2 * (((ξ i - ξ' i) ^ 2 : ℚ) : ℝ) := by
      simp only [sqDist, ptA]
      apply Finset.sum_congr rfl; intros; push_cast; ring
    rw [h]
    exact sum_mem fun i _ => mul_mem (huF i) (rat_mem F _)
  have hBB : ∀ y y' : ι → ℚ, sqDist (ptB u y) (ptB u y') ∈ F := by
    intro y y'
    have h : sqDist (ptB u y) (ptB u y') = ∑ i, (((y i - y' i) ^ 2 : ℚ) : ℝ) * (u i ^ 2)⁻¹ := by
      simp only [sqDist, ptB]
      apply Finset.sum_congr rfl
      intro i _
      have := hu i
      push_cast; field_simp
    rw [h]
    exact sum_mem fun i _ => mul_mem (rat_mem F _) (F.inv_mem (huF i))
  apply adjoin_le_iff.mpr
  rintro x ⟨p, hp, q, hq, rfl⟩
  rcases hp with ⟨ξ, hξ, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases hq with ⟨ξ', hξ', rfl⟩ | ⟨y', hy', rfl⟩
  · exact hAA ξ ξ'
  · obtain ⟨r, hr⟩ := hc ξ hξ y' hy'
    rw [hr]; exact rat_mem F r
  · obtain ⟨r, hr⟩ := hc ξ' hξ' y hy
    rw [sqDist_comm, hr]; exact rat_mem F r
  · exact hBB y y'

/-- **The squared cross-distances are rational**, by the secular equation
`θ + ∑ ρ_i / (θ - s_i) = C`. -/
theorem cross_rational (P : Finset ι) (s ρ : ι → ℚ) (θ : ℝ) (C : ℚ)
    (hs : ∀ i ∈ P, (s i : ℝ) < θ) (hρ : ∀ i ∈ P, 0 < ρ i)
    (hsec : θ + ∑ i ∈ P, (ρ i : ℝ) / (θ - s i) = C) (u : ι → ℝ) (hu0 : ∀ i, u i ≠ 0)
    (huP : ∀ i ∈ P, u i ^ 2 = (θ - s i) / ρ i) (hu1 : ∀ i ∉ P, u i = 1)
    (ξ : ι → ℚ) (hξ : ξ ∈ ellQ P ρ) (y : ι → ℚ) (hy : y ∈ boxQ P) :
    ∃ q : ℚ, sqDist (ptA u ξ) (ptB u y) = q := by
  refine ⟨C + ∑ i ∈ P, (-(s i * (ξ i ^ 2 / ρ i)) - 2 * ξ i * y i) + ∑ i ∈ Pᶜ, (ξ i - y i) ^ 2, ?_⟩
  have hsum : (∑ i ∈ P, ((ξ i : ℝ) ^ 2 / ρ i)) = 1 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hξ.1
    push_cast at this
    exact this
  have hP : ∑ i ∈ P, (ptA u ξ i - ptB u y i) ^ 2 =
      θ * ∑ i ∈ P, ((ξ i : ℝ) ^ 2 / ρ i) + ∑ i ∈ P, (-(s i * ((ξ i : ℝ) ^ 2 / ρ i)) - 2 * ξ i * y i)
        + ∑ i ∈ P, (ρ i : ℝ) / (θ - s i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h1 := hu0 i
    have h2 : (ρ i : ℝ) ≠ 0 := by exact_mod_cast (hρ i hi).ne'
    have h3 : θ - s i ≠ 0 := by have := hs i hi; intro h; linarith
    have hy2 : (y i : ℝ) ^ 2 = 1 := by
      rcases hy.1 i hi with h | h <;> simp [h]
    have e : (ptA u ξ i - ptB u y i) ^ 2 =
        u i ^ 2 * (ξ i : ℝ) ^ 2 - 2 * ξ i * y i + (y i : ℝ) ^ 2 / u i ^ 2 := by
      simp only [ptA, ptB]; field_simp; ring
    rw [e, hy2, huP i hi]
    field_simp
    ring
  have hZ : ∑ i ∈ Pᶜ, (ptA u ξ i - ptB u y i) ^ 2 = ∑ i ∈ Pᶜ, ((ξ i : ℝ) - y i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∉ P := Finset.mem_compl.mp hi
    simp [ptA, ptB, hu1 i hi']
  have hsec' : ∑ i ∈ P, (ρ i : ℝ) / (θ - s i) = C - θ := by linarith
  rw [sqDist, ← Finset.sum_add_sum_compl P, hP, hZ, hsum, hsec']
  push_cast
  ring

end DistanceFields
