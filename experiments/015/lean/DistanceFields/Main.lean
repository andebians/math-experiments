import DistanceFields.Geometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial Matrix IntermediateField
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem span_diff_top {S : Set (ι → ℝ)} (hS : affineSpan ℝ S = ⊤) {p : ι → ℝ} (hp : p ∈ S) :
    Submodule.span ℝ ((fun s => s - p) '' S) = ⊤ := by
  have h := vectorSpan_eq_span_vsub_set_right ℝ hp
  rw [← direction_affineSpan, hS, AffineSubspace.direction_top] at h
  rw [h]
  rfl

/-- A vector orthogonal to all differences of an affinely spanning set is zero. -/
theorem perp_zero {S : Set (ι → ℝ)} (hS : affineSpan ℝ S = ⊤) {p : ι → ℝ} (hp : p ∈ S)
    {v : ι → ℝ} (h : ∀ s ∈ S, v ⬝ᵥ (s - p) = 0) : v = 0 := by
  have key : ∀ w ∈ Submodule.span ℝ ((fun s => s - p) '' S), v ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s, hs, rfl⟩ := hw
      exact h s hs
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  exact dotProduct_self_eq_zero.mp (key v (by rw [span_diff_top hS hp]; trivial))

/-- An invertible matrix whose columns are differences `a - a₀` of points of `A`. -/
theorem exists_frame {A : Set (ι → ℝ)} (hA : affineSpan ℝ A = ⊤) {a₀ : ι → ℝ} (ha₀ : a₀ ∈ A) :
    ∃ U U' : Matrix ι ι ℝ, U * U' = 1 ∧ ∀ j, ∃ a ∈ A, ∀ i, U i j = a i - a₀ i := by
  classical
  have hspan := span_diff_top hA ha₀
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℝ ((fun s => s - a₀) '' A)
  have hb : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : b → ι → ℝ)) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let B₀ := Module.Basis.mk hli hb
  have : Finite b := Module.Finite.finite_basis B₀
  have := Fintype.ofFinite b
  have hcard : Fintype.card ι = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis B₀, Module.finrank_fintype_fun_eq_card]
  let e : ι ≃ b := Fintype.equivOfCardEq hcard
  let Bs := B₀.reindex e.symm
  refine ⟨(Pi.basisFun ℝ ι).toMatrix Bs, Bs.toMatrix (Pi.basisFun ℝ ι),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, fun j => ?_⟩
  obtain ⟨a, ha, hab⟩ := hbS (e j).2
  refine ⟨a, ha, fun i => ?_⟩
  have h1 : Bs j = (e j : ι → ℝ) := by simp [Bs, B₀]
  rw [Module.Basis.toMatrix_apply, h1, ← hab]
  simp

/-- A real vector with rational pairings against a spanning set of rational vectors is rational. -/
theorem rat_of_pairing {x' : ι → ℝ} {Y : Set (ι → ℚ)}
    (spanY : ∀ v : ι → ℝ, (∀ y ∈ Y, v ⬝ᵥ liftQ y = 0) → v = 0)
    (h : ∀ y ∈ Y, ∃ q : ℚ, x' ⬝ᵥ liftQ y = q) : ∃ x : ι → ℚ, liftQ x = x' := by
  suffices hs : ∀ i, ∃ q : ℚ, x' i = q by
    choose x hx using hs
    exact ⟨x, funext fun i => (hx i).symm⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hcon
  obtain ⟨L, hL1, hLi⟩ := exists_sep hi
  have hv := spanY (fun j => toR L (x' j)) (fun y hy => by
    obtain ⟨q, hq⟩ := h y hy
    have e2 : (fun j => toR L (x' j)) ⬝ᵥ liftQ y = toR L (x' ⬝ᵥ liftQ y) := by
      simp only [dotProduct, liftQ, map_sum, lin_rat', Rat.smul_def, mul_comm]
    rw [e2, hq, toR_apply, L_rat, hL1]
    simp)
  have := congrFun hv i
  simp [toR_apply, hLi] at this

/-- **Reduction to the normal form.** For affinely spanning `A`, `B` with rational squared
cross-distances there are a positive definite `G` with inverse `H`, vectors `d = G e`, and
spanning sets `X`, `Y` of rational points, such that the three families of squared distances from
the base points are the quadratic polynomials of `normal_main`, the spaces of forms vanishing on
`X` and `Y` have dimension at most the defects of `A` and `B`, and every subfield of `ℝ` that
contains the entries of `G` and `H` contains the distance field. -/
theorem reduction (A B : Set (ι → ℝ)) (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) :
    ∃ (G H : Matrix ι ι ℝ) (d e : ι → ℝ) (X Y : Set (ι → ℚ)),
      G.PosDef ∧ G * H = 1 ∧ G *ᵥ e = d ∧ (0 : ι → ℚ) ∈ Y ∧
      (∀ v : ι → ℝ, (∀ x ∈ X, v ⬝ᵥ liftQ x = 0) → v = 0) ∧
      (∀ v : ι → ℝ, (∀ y ∈ Y, v ⬝ᵥ liftQ y = 0) → v = 0) ∧
      (∀ x ∈ X, ∃ q : ℚ, liftQ x ⬝ᵥ G *ᵥ liftQ x + ((-2 : ℚ) : ℝ) * liftQ x ⬝ᵥ d = q) ∧
      (∃ q : ℚ, d ⬝ᵥ e = q) ∧
      (∀ y ∈ Y, ∃ q : ℚ, liftQ y ⬝ᵥ H *ᵥ liftQ y + ((2 : ℚ) : ℝ) * liftQ y ⬝ᵥ e = q) ∧
      Module.finrank ℝ (formSpace X ((-2 : ℚ) : ℝ)) ≤ defect A ∧
      Module.finrank ℝ (formSpace Y ((2 : ℚ) : ℝ)) ≤ defect B ∧
      ∀ K : IntermediateField ℚ ℝ, (∀ i j, G i j ∈ K) → (∀ i j, H i j ∈ K) →
        distField A B ≤ K := by
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := (affineSpan_nonempty ℝ).mp (by rw [hA]; exact ⟨0, trivial⟩)
  obtain ⟨b₀, hb₀⟩ : B.Nonempty := (affineSpan_nonempty ℝ).mp (by rw [hB]; exact ⟨0, trivial⟩)
  obtain ⟨U, U', hUU', hcol⟩ := exists_frame hA ha₀
  have hU'U : U' * U = 1 := mul_eq_one_comm.mp hUU'
  have hTT : Uᵀ * U'ᵀ = 1 := by rw [← transpose_mul, hU'U, transpose_one]
  have hTT' : U'ᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUU', transpose_one]
  obtain ⟨G, hG⟩ : ∃ G, G = Uᵀ * U := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = U' * U'ᵀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = b₀ - a₀ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Uᵀ *ᵥ w := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = U' *ᵥ w := ⟨_, rfl⟩
  have pos : G.PosDef := by
    have := Matrix.PosDef.conjTranspose_mul_self U (fun v v' h => by
      have := congrArg (fun z => U' *ᵥ z) h
      simpa [mulVec_mulVec, hU'U] using this)
    rw [hG]
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hGH : G * H = 1 := by
    rw [hG, hH]
    calc Uᵀ * U * (U' * U'ᵀ) = Uᵀ * (U * U') * U'ᵀ := by simp only [mul_assoc]
      _ = 1 := by rw [hUU', mul_one, hTT]
  have hGe : G *ᵥ e = d := by rw [hG, he, hd, mulVec_mulVec, mul_assoc, hUU', mul_one]
  have adj : ∀ (M : Matrix ι ι ℝ) (v z : ι → ℝ), v ⬝ᵥ Mᵀ *ᵥ z = (M *ᵥ v) ⬝ᵥ z := by
    intro M v z; rw [dotProduct_mulVec, vecMul_transpose]
  have adj' : ∀ (M : Matrix ι ι ℝ) (v z : ι → ℝ), v ⬝ᵥ M *ᵥ z = (Mᵀ *ᵥ v) ⬝ᵥ z := by
    intro M v z; rw [← adj, transpose_transpose]
  have pair : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, (a - a₀) ⬝ᵥ (b - b₀) = q := by
    intro a ha b hb
    obtain ⟨q1, h1⟩ := cross a ha b₀ hb₀
    obtain ⟨q2, h2⟩ := cross a₀ ha₀ b hb
    obtain ⟨q3, h3⟩ := cross a ha b hb
    obtain ⟨q4, h4⟩ := cross a₀ ha₀ b₀ hb₀
    refine ⟨(q1 + q2 - q3 - q4) / 2, ?_⟩
    have h : (a - a₀) ⬝ᵥ (b - b₀) =
        (sqDist a b₀ + sqDist a₀ b - sqDist a b - sqDist a₀ b₀) / 2 := by
      simp only [sqDist, dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [h, h1, h2, h3, h4]
    push_cast
    ring
  let Y : Set (ι → ℚ) := {y | ∃ b ∈ B, liftQ y = Uᵀ *ᵥ (b - b₀)}
  let X : Set (ι → ℚ) := {x | ∃ a ∈ A, liftQ x = U' *ᵥ (a - a₀)}
  have hYall : ∀ b ∈ B, ∃ y ∈ Y, liftQ y = Uᵀ *ᵥ (b - b₀) := by
    intro b hb
    have hj : ∀ j, ∃ q : ℚ, (Uᵀ *ᵥ (b - b₀)) j = q := by
      intro j
      obtain ⟨a, ha, hcolj⟩ := hcol j
      obtain ⟨q, hq⟩ := pair a ha b hb
      refine ⟨q, ?_⟩
      rw [← hq]
      simp only [mulVec, dotProduct, transpose_apply, hcolj, Pi.sub_apply]
    choose y hy using hj
    exact ⟨y, ⟨b, hb, funext fun j => (hy j).symm⟩, funext fun j => (hy j).symm⟩
  have zeroY : (0 : ι → ℚ) ∈ Y := ⟨b₀, hb₀, by funext i; simp [liftQ]⟩
  have spanY : ∀ v : ι → ℝ, (∀ y ∈ Y, v ⬝ᵥ liftQ y = 0) → v = 0 := by
    intro v hv
    have h0 : U *ᵥ v = 0 := perp_zero hB hb₀ (fun b hb => by
      obtain ⟨y, hy, hyb⟩ := hYall b hb
      rw [← adj, ← hyb]
      exact hv y hy)
    have := congrArg (fun z => U' *ᵥ z) h0
    simpa [mulVec_mulVec, hU'U] using this
  have hXall : ∀ a ∈ A, ∃ x ∈ X, liftQ x = U' *ᵥ (a - a₀) := by
    intro a ha
    obtain ⟨x, hx⟩ := rat_of_pairing spanY (x' := U' *ᵥ (a - a₀)) (fun y hy => by
      obtain ⟨b, hb, hyb⟩ := hy
      obtain ⟨q, hq⟩ := pair a ha b hb
      refine ⟨q, ?_⟩
      rw [hyb, adj, mulVec_mulVec, hUU', one_mulVec, hq])
    exact ⟨x, ⟨a, ha, hx⟩, hx⟩
  have spanX : ∀ v : ι → ℝ, (∀ x ∈ X, v ⬝ᵥ liftQ x = 0) → v = 0 := by
    intro v hv
    have h0 : U'ᵀ *ᵥ v = 0 := perp_zero hA ha₀ (fun a ha => by
      obtain ⟨x, hx, hxa⟩ := hXall a ha
      rw [← adj', ← hxa]
      exact hv x hx)
    have := congrArg (fun z => Uᵀ *ᵥ z) h0
    simpa [mulVec_mulVec, hTT] using this
  have expand : ∀ p w' : ι → ℝ, (p - w') ⬝ᵥ (p - w') = p ⬝ᵥ p - 2 * p ⬝ᵥ w' + w' ⬝ᵥ w' := by
    intro p w'
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w' p]
    ring
  have expand2 : ∀ p w' : ι → ℝ, (p + w') ⬝ᵥ (p + w') = p ⬝ᵥ p + 2 * p ⬝ᵥ w' + w' ⬝ᵥ w' := by
    intro p w'
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w' p]
    ring
  have e4 : sqDist a₀ b₀ = w ⬝ᵥ w := by rw [sqDist_comm, sqDist_eq, hw]
  obtain ⟨q4, h4⟩ := cross a₀ ha₀ b₀ hb₀
  have hX : ∀ x ∈ X, ∃ q : ℚ,
      liftQ x ⬝ᵥ G *ᵥ liftQ x + ((-2 : ℚ) : ℝ) * liftQ x ⬝ᵥ d = q := by
    rintro x ⟨a, ha, hxa⟩
    obtain ⟨q1, h1⟩ := cross a ha b₀ hb₀
    refine ⟨q1 - q4, ?_⟩
    have hUx : U *ᵥ liftQ x = a - a₀ := by rw [hxa, mulVec_mulVec, hUU', one_mulVec]
    have e1 : liftQ x ⬝ᵥ G *ᵥ liftQ x = (a - a₀) ⬝ᵥ (a - a₀) := by
      rw [hG, ← mulVec_mulVec, adj, hUx]
    have e2 : liftQ x ⬝ᵥ d = (a - a₀) ⬝ᵥ w := by rw [hd, adj, hUx]
    have e3 : sqDist a b₀ = (a - a₀) ⬝ᵥ (a - a₀) - 2 * (a - a₀) ⬝ᵥ w + w ⬝ᵥ w := by
      rw [sqDist_eq, ← expand, hw]
      congr 1 <;> abel
    rw [e1, e2]
    push_cast
    rw [← h1, ← h4, e3, e4]
    ring
  have hc : ∃ q : ℚ, d ⬝ᵥ e = q := by
    refine ⟨q4, ?_⟩
    rw [← h4, e4, hd, he, dotProduct_comm, adj, mulVec_mulVec, hUU', one_mulVec]
  have hY : ∀ y ∈ Y, ∃ q : ℚ,
      liftQ y ⬝ᵥ H *ᵥ liftQ y + ((2 : ℚ) : ℝ) * liftQ y ⬝ᵥ e = q := by
    rintro y ⟨b, hb, hyb⟩
    obtain ⟨q2, h2⟩ := cross a₀ ha₀ b hb
    refine ⟨q2 - q4, ?_⟩
    have hUy : U'ᵀ *ᵥ liftQ y = b - b₀ := by rw [hyb, mulVec_mulVec, hTT', one_mulVec]
    have e1 : liftQ y ⬝ᵥ H *ᵥ liftQ y = (b - b₀) ⬝ᵥ (b - b₀) := by
      rw [hH, ← mulVec_mulVec, adj', hUy]
    have e2 : liftQ y ⬝ᵥ e = (b - b₀) ⬝ᵥ w := by rw [he, adj', hUy]
    have e3 : sqDist a₀ b = (b - b₀) ⬝ᵥ (b - b₀) + 2 * (b - b₀) ⬝ᵥ w + w ⬝ᵥ w := by
      rw [sqDist_comm, sqDist_eq, ← expand2, hw]
      congr 1 <;> abel
    rw [e1, e2]
    push_cast
    rw [← h2, ← h4, e3, e4]
    ring
  refine ⟨G, H, d, e, X, Y, pos, hGH, hGe, zeroY, spanX, spanY, hX, hc, hY,
    formSpace_le_defect A a₀ hU'U X hXall (by norm_num),
    formSpace_le_defect B b₀ hTT Y hYall (by norm_num), fun K hGm hHm => ?_⟩
  have ratmem : ∀ r : ℚ, (r : ℝ) ∈ K := fun r => (K).algebraMap_mem r
  have quad_mem : ∀ M : Matrix ι ι ℝ, (∀ i j, M i j ∈ K) → ∀ z : ι → ℚ,
      liftQ z ⬝ᵥ M *ᵥ liftQ z ∈ K := by
    intro M hM z
    exact sum_mem fun i _ => mul_mem (ratmem _) (sum_mem fun j _ => mul_mem (hM i j) (ratmem _))
  have liftsub : ∀ z z' : ι → ℚ, liftQ (z - z') = liftQ z - liftQ z' := by
    intro z z'; funext i; simp [liftQ]
  apply adjoin_le_iff.mpr
  have AA : ∀ a ∈ A, ∀ a' ∈ A, sqDist a a' ∈ K := by
    intro a ha a' ha'
    obtain ⟨x, -, hxa⟩ := hXall a ha
    obtain ⟨x', -, hxa'⟩ := hXall a' ha'
    have hUx : U *ᵥ liftQ (x - x') = a - a' := by
      rw [liftsub, mulVec_sub, hxa, hxa', mulVec_mulVec, mulVec_mulVec, hUU', one_mulVec,
        one_mulVec]
      abel
    have h : sqDist a a' = liftQ (x - x') ⬝ᵥ G *ᵥ liftQ (x - x') := by
      rw [sqDist_eq, hG, ← mulVec_mulVec, adj, hUx]
    rw [h]
    exact quad_mem G hGm _
  have BB : ∀ b ∈ B, ∀ b' ∈ B, sqDist b b' ∈ K := by
    intro b hb b' hb'
    obtain ⟨y, -, hyb⟩ := hYall b hb
    obtain ⟨y', -, hyb'⟩ := hYall b' hb'
    have hUy : U'ᵀ *ᵥ liftQ (y - y') = b - b' := by
      rw [liftsub, mulVec_sub, hyb, hyb', mulVec_mulVec, mulVec_mulVec, hTT', one_mulVec,
        one_mulVec]
      abel
    have h : sqDist b b' = liftQ (y - y') ⬝ᵥ H *ᵥ liftQ (y - y') := by
      rw [sqDist_eq, hH, ← mulVec_mulVec, adj', hUy]
    rw [h]
    exact quad_mem H hHm _
  have AB : ∀ a ∈ A, ∀ b ∈ B, sqDist a b ∈ K := by
    intro a ha b hb
    obtain ⟨q, hq⟩ := cross a ha b hb
    rw [hq]
    exact ratmem q
  rintro _ ⟨p, hp, q, hq, rfl⟩
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact AA p hp q hq
  · exact AB p hp q hq
  · rw [sqDist_comm]; exact AB q hq p hp
  · exact BB p hp q hq

/-- **Theorem 1, part 2.** Let `A`, `B` affinely span `ℝ^ι`, with all squared cross-distances
rational, and let the defect of `A` be at most one. Then the field generated by all squared
distances in `A ∪ B` is a number field of degree at most `1 + min (r, δ(B))`, and every embedding
of it into `ℂ` has real image. -/
theorem main_theorem (A B : Set (ι → ℝ)) (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) (dA : defect A ≤ 1) :
    FiniteDimensional ℚ (distField A B) ∧
      Module.finrank ℚ (distField A B) ≤ 1 + min (Fintype.card ι) (defect B) ∧
      ∀ σ : distField A B →+* ℂ, ∀ x, (σ x).im = 0 := by
  obtain ⟨G, H, d, e, X, Y, pos, hGH, hGe, zeroY, spanX, spanY, hX, hc, hY, defA, dB, hK⟩ :=
    reduction A B hA hB cross
  obtain ⟨t, hGm, hHm, hfd, hfr, hσ⟩ :=
    normal_main pos hGH hGe X Y zeroY spanX spanY hX hc hY (defA.trans dA)
  have hle : distField A B ≤ ℚ⟮t⟯ := hK _ hGm hHm
  have inj : Function.Injective (inclusion hle).toLinearMap := inclusion_injective hle
  have hfdK : FiniteDimensional ℚ (distField A B) := FiniteDimensional.of_injective _ inj
  refine ⟨hfdK, ?_, ?_⟩
  · have h1 := LinearMap.finrank_le_finrank_of_injective inj
    omega
  · intro σ x
    have hint : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
    have hroot : σ x ∈ (minpoly ℚ x).rootSet ℂ := by
      rw [mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply σ.toRatAlgHom x (minpoly ℚ x)
      rw [minpoly.aeval, map_zero] at h
      exact h
    have hmin : minpoly ℚ (inclusion hle x) = minpoly ℚ x :=
      minpoly.algHom_eq (inclusion hle) (inclusion_injective hle) x
    have halg : Algebra.IsAlgebraic ℚ ℚ⟮t⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮t⟯
    rw [← hmin, ← halg.range_eval_eq_rootSet_minpoly ℂ (inclusion hle x)] at hroot
    obtain ⟨ψ, hψ⟩ := hroot
    rw [← hψ]
    exact real_image ψ (hσ ψ) _ (inclusion hle x).2

theorem distField_comm (A B : Set (ι → ℝ)) : distField A B = distField B A := by
  simp only [distField, Set.union_comm]

/-- A `ℚ`-subspace of `ℝ` of dimension at most one that contains `1` consists of rationals. -/
theorem rat_of_finrank_le_one {W : Submodule ℚ ℝ} [FiniteDimensional ℚ W]
    (h : Module.finrank ℚ W ≤ 1) (one : (1 : ℝ) ∈ W) {x : ℝ} (hx : x ∈ W) : ∃ q : ℚ, x = q := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
  obtain ⟨c₁, h₁⟩ := hv ⟨1, one⟩
  obtain ⟨c₂, h₂⟩ := hv ⟨x, hx⟩
  have e₁ : (c₁ : ℝ) * (v : ℝ) = 1 := by
    have := congrArg Subtype.val h₁
    simpa [Rat.smul_def] using this
  have e₂ : (c₂ : ℝ) * (v : ℝ) = x := by
    have := congrArg Subtype.val h₂
    simpa [Rat.smul_def] using this
  have hc : (c₁ : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e₁; exact zero_ne_one e₁
  refine ⟨c₂ / c₁, ?_⟩
  push_cast
  rw [← e₂]
  field_simp
  linear_combination (c₂ : ℝ) * e₁

/-- **Theorem 1, part 1, for the first set.** If no nonzero polynomial function of degree at most
two vanishes on `A`, the distance field is `ℚ`. -/
theorem defect_zero_left (A B : Set (ι → ℝ)) (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) (dA : defect A = 0) :
    distField A B = ⊥ := by
  obtain ⟨G, H, d, e, X, Y, pos, hGH, -, -, -, -, hX, -, -, defA, -, hK⟩ :=
    reduction A B hA hB cross
  have sym : Gᵀ = G := by
    have := pos.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have r := rank_formSpace sym d X (-2) hX
  have hr : Module.finrank ℚ (Submodule.span ℚ (insert 1 (Set.range (packV G d)))) ≤ 1 := by
    omega
  have : FiniteDimensional ℚ (Submodule.span ℚ (insert 1 (Set.range (packV G d)))) :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range _).insert 1)
  have hG : ∀ i j, G i j ∈ (⊥ : IntermediateField ℚ ℝ) := by
    intro i j
    obtain ⟨q, hq⟩ := rat_of_finrank_le_one hr (Submodule.subset_span (Set.mem_insert 1 _))
      (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨Sum.inl (i, j), rfl⟩))
    have hq' : G i j = q := hq
    rw [hq']
    exact (⊥ : IntermediateField ℚ ℝ).algebraMap_mem q
  exact eq_bot_iff.mpr (hK ⊥ hG (inv_mem ⊥ hG hGH))

/-- **Theorem 1, part 1.** If one of the two sets has defect zero, the distance field is `ℚ`. -/
theorem defect_zero (A B : Set (ι → ℝ)) (hA : affineSpan ℝ A = ⊤) (hB : affineSpan ℝ B = ⊤)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) (h0 : defect A = 0 ∨ defect B = 0) :
    distField A B = ⊥ := by
  rcases h0 with h | h
  · exact defect_zero_left A B hA hB cross h
  · rw [distField_comm]
    exact defect_zero_left B A hB hA (fun b hb a ha => by
      obtain ⟨q, hq⟩ := cross a ha b hb
      exact ⟨q, by rw [sqDist_comm, hq]⟩) h

end DistanceFields

namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The squared distance of `sqDist` is the square of the Euclidean distance. -/
theorem sqDist_ofLp (a b : EuclideanSpace ℝ ι) : sqDist a.ofLp b.ofLp = dist a b ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [sqDist, Real.dist_eq, sq_abs]

/-- **Theorem 1 for subsets of Euclidean space**, with Mathlib's metric. The coordinate map
`WithLp.ofLp` identifies `EuclideanSpace ℝ ι` with `ι → ℝ`. -/
theorem main_euclidean (A B : Set (EuclideanSpace ℝ ι)) (hA : affineSpan ℝ A = ⊤)
    (hB : affineSpan ℝ B = ⊤) (cross : ∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, dist a b ^ 2 = q)
    (dA : defect (WithLp.ofLp '' A) ≤ 1) :
    FiniteDimensional ℚ (distField (WithLp.ofLp '' A) (WithLp.ofLp '' B)) ∧
      Module.finrank ℚ (distField (WithLp.ofLp '' A) (WithLp.ofLp '' B)) ≤
        1 + min (Fintype.card ι) (defect (WithLp.ofLp '' B)) ∧
      ∀ σ : distField (WithLp.ofLp '' A) (WithLp.ofLp '' B) →+* ℂ, ∀ x, (σ x).im = 0 := by
  have tr : ∀ S : Set (EuclideanSpace ℝ ι), affineSpan ℝ S = ⊤ →
      affineSpan ℝ (WithLp.ofLp '' S) = ⊤ := by
    intro S hS
    have h := AffineSubspace.map_span
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.toAffineMap S
    rw [hS, AffineMap.map_top_of_surjective _ (WithLp.linearEquiv 2 ℝ (ι → ℝ)).surjective]
      at h
    exact h.symm
  refine main_theorem _ _ (tr A hA) (tr B hB) ?_ dA
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨q, hq⟩ := cross a ha b hb
  exact ⟨q, by rw [sqDist_ofLp, hq]⟩

end DistanceFields
