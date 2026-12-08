import BoxFamily.Core
import FormalConjectures.Arxiv.«2602.02349».IntegralBoxUniqueness

/-!
# An infinite family of volumes with exactly two integral boxes of minimal surface:
the bridge from the combinatorial core (`BoxFamily/Core.lean`) to the definitions of
`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean` (google-deepmind/formal-conjectures).

Main results:

* `BoxFamily.main_theorem`: the statement of Theorem 2.1 of the paper, with the nine prime values
  as explicit natural numbers: if `1 ≤ s`, `-4.94 s ≤ u ≤ 0.96 s` and the nine values `L_ij(s,u)`
  are primes `p_ij`, then `n = ∏ p_ij` is squarefree and has exactly two minimisers in the sense
  of `Arxiv.«2602.02349».IsMinimizer` (dimension 3): the sorted row-product triple and the sorted
  column-product triple.
* `BoxFamily.exactly_two`: the same without naming the two minimisers.
* `BoxFamily.not_unique`: in particular `¬ ∃! d : SideTuple n 3, IsMinimizer d`.
* `BoxFamily.minimum_surface_box_unique_false`: the negation of the statement
  `Arxiv.«2602.02349».minimum_surface_box_unique`, via the member `(s,u) = (282,-275)`.
-/

open Arxiv.«2602.02349»

namespace BoxFamily

/- ### Unfolding the definitions of the repository in dimension three -/

theorem halfSurface_three {n : ℕ} (d : SideTuple n 3) :
    halfSurfaceArea d
      = (d 1 : ℕ) * (d 2 : ℕ) + (d 0 : ℕ) * (d 2 : ℕ) + (d 0 : ℕ) * (d 1 : ℕ) := by
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp [halfSurfaceArea, Fin.sum_univ_three, e0, e1, e2]

theorem admissible_iff {n : ℕ} (d : SideTuple n 3) :
    IsAdmissible d ↔ (0 < (d 0 : ℕ) ∧ 0 < (d 1 : ℕ) ∧ 0 < (d 2 : ℕ))
      ∧ ((d 0 : ℕ) ≤ d 1 ∧ (d 1 : ℕ) ≤ d 2)
      ∧ (d 0 : ℕ) * (d 1 : ℕ) * (d 2 : ℕ) = n := by
  unfold IsAdmissible
  rw [Fin.prod_univ_three, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, hm, hp⟩
    refine ⟨⟨h0, h1, h2⟩, ⟨?_, ?_⟩, hp⟩
    · exact hm (by decide : (0 : Fin 3) ≤ 1)
    · exact hm (by decide : (1 : Fin 3) ≤ 2)
  · rintro ⟨⟨h0, h1, h2⟩, ⟨h01, h12⟩, hp⟩
    refine ⟨⟨h0, h1, h2, by simp⟩, ?_, hp⟩
    intro i j hij
    have h01' : d 0 ≤ d 1 := h01
    have h12' : d 1 ≤ d 2 := h12
    fin_cases i <;> fin_cases j <;> first
      | exact le_refl _
      | exact h01'
      | exact h12'
      | exact le_trans h01' h12'
      | (exfalso; revert hij; decide)

/- ### Sorted triples -/

/-- `(x, y, z)` is a rearrangement of `(a, b, c)`. -/
def Perm3 (x y z a b c : ℕ) : Prop :=
  (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨ (x = b ∧ y = a ∧ z = c) ∨
    (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)

theorem sorted_perm_unique {x y z x' y' z' a b c : ℕ} (h : Perm3 x y z a b c)
    (h' : Perm3 x' y' z' a b c) (hxy : x ≤ y) (hyz : y ≤ z) (hxy' : x' ≤ y') (hyz' : y' ≤ z') :
    x = x' ∧ y = y' ∧ z = z' := by
  unfold Perm3 at h h'
  rcases h with h | h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' | h' <;> omega

theorem perm3_surface {x y z a b c : ℕ} (h : Perm3 x y z a b c) :
    y * z + x * z + x * y = b * c + a * c + a * b := by
  unfold Perm3 at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

theorem perm3_mem {x y z a b c : ℕ} (h : Perm3 x y z a b c) : a = x ∨ a = y ∨ a = z := by
  unfold Perm3 at h
  rcases h with h | h | h | h | h | h <;> omega

theorem admissible_sorted {n x y z : ℕ} (hn : 0 < n) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x * y * z = n) :
    ∃ d : SideTuple n 3, IsAdmissible d ∧ (d 0 : ℕ) = x ∧ (d 1 : ℕ) = y ∧ (d 2 : ℕ) = z := by
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · simp at h; omega
    · exact h0
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hz0 : 0 < z := lt_of_lt_of_le hy0 hyz
  have hxn : x < n + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hn ⟨y * z, by rw [← h]; ring⟩)
  have hyn : y < n + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hn ⟨x * z, by rw [← h]; ring⟩)
  have hzn : z < n + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hn ⟨x * y, by rw [← h]; ring⟩)
  refine ⟨![⟨x, hxn⟩, ⟨y, hyn⟩, ⟨z, hzn⟩], ?_, rfl, rfl, rfl⟩
  rw [admissible_iff]
  exact ⟨⟨hx0, hy0, hz0⟩, ⟨hxy, hyz⟩, h⟩

/-- Every factorisation `a * b * c = n` is realised by a sorted (admissible) tuple. -/
theorem exists_admissible {n a b c : ℕ} (hn : 0 < n) (h : a * b * c = n) :
    ∃ d : SideTuple n 3, IsAdmissible d ∧ Perm3 (d 0) (d 1) (d 2) a b c := by
  unfold Perm3
  rcases le_total a b with hab | hab
  · rcases le_total b c with hbc | hbc
    · obtain ⟨d, hd, e0, e1, e2⟩ := admissible_sorted hn hab hbc h
      exact ⟨d, hd, by rw [e0, e1, e2]; simp⟩
    · rcases le_total a c with hac | hac
      · obtain ⟨d, hd, e0, e1, e2⟩ := admissible_sorted hn hac hbc (by rw [← h]; ring)
        exact ⟨d, hd, by rw [e0, e1, e2]; simp⟩
      · obtain ⟨d, hd, e0, e1, e2⟩ := admissible_sorted hn hac hab (by rw [← h]; ring)
        exact ⟨d, hd, by rw [e0, e1, e2]; simp⟩
  · rcases le_total a c with hac | hac
    · obtain ⟨d, hd, e0, e1, e2⟩ := admissible_sorted hn hab hac (by rw [← h]; ring)
      exact ⟨d, hd, by rw [e0, e1, e2]; simp⟩
    · rcases le_total b c with hbc | hbc
      · obtain ⟨d, hd, e0, e1, e2⟩ := admissible_sorted hn hbc hac (by rw [← h]; ring)
        exact ⟨d, hd, by rw [e0, e1, e2]; simp⟩
      · obtain ⟨d, hd, e0, e1, e2⟩ := admissible_sorted hn hbc hab (by rw [← h]; ring)
        exact ⟨d, hd, by rw [e0, e1, e2]; simp⟩

/- ### From factorisations to distributions -/

/-- Product of the values assigned to side `k`. -/
def sideProd (k : Fin 3) : List (Fin 3) → List ℕ → ℕ
  | a :: as, p :: ps => if a = k then p * sideProd k as ps else sideProd k as ps
  | _, _ => 1

/-- Product of the values not assigned to side `k`. -/
def coProd (k : Fin 3) : List (Fin 3) → List ℕ → ℕ
  | a :: as, p :: ps => if a = k then coProd k as ps else p * coProd k as ps
  | _, _ => 1

theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

theorem sideProd_mul_12 : ∀ (as : List (Fin 3)) (ps : List ℕ),
    sideProd 1 as ps * sideProd 2 as ps = coProd 0 as ps
  | [], _ => by simp [sideProd, coProd]
  | _ :: _, [] => by simp [sideProd, coProd]
  | a :: as, p :: ps => by
    have ih := sideProd_mul_12 as ps
    rcases fin3_cases a with rfl | rfl | rfl <;> simp [sideProd, coProd, ← ih] <;> ring

theorem sideProd_mul_02 : ∀ (as : List (Fin 3)) (ps : List ℕ),
    sideProd 0 as ps * sideProd 2 as ps = coProd 1 as ps
  | [], _ => by simp [sideProd, coProd]
  | _ :: _, [] => by simp [sideProd, coProd]
  | a :: as, p :: ps => by
    have ih := sideProd_mul_02 as ps
    rcases fin3_cases a with rfl | rfl | rfl <;> simp [sideProd, coProd, ← ih] <;> ring

theorem sideProd_mul_01 : ∀ (as : List (Fin 3)) (ps : List ℕ),
    sideProd 0 as ps * sideProd 1 as ps = coProd 2 as ps
  | [], _ => by simp [sideProd, coProd]
  | _ :: _, [] => by simp [sideProd, coProd]
  | a :: as, p :: ps => by
    have ih := sideProd_mul_01 as ps
    rcases fin3_cases a with rfl | rfl | rfl <;> simp [sideProd, coProd, ← ih] <;> ring

/-- A factorisation of a product of primes into three factors distributes the primes. -/
theorem exists_distribution : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ∀ a b c : ℕ,
    a * b * c = ps.prod →
    ∃ as : List (Fin 3), as.length = ps.length ∧
      a = sideProd 0 as ps ∧ b = sideProd 1 as ps ∧ c = sideProd 2 as ps
  | [], _, a, b, c, h => by
    simp only [List.prod_nil] at h
    have ha : a = 1 := Nat.dvd_one.mp (Dvd.intro (b * c) (by rw [← mul_assoc]; exact h))
    have hb : b = 1 := Nat.dvd_one.mp (Dvd.intro (a * c) (by rw [← h]; ring))
    have hc : c = 1 := Nat.dvd_one.mp (Dvd.intro_left (a * b) h)
    exact ⟨[], rfl, by simp [sideProd, ha], by simp [sideProd, hb], by simp [sideProd, hc]⟩
  | p :: ps, hps, a, b, c, h => by
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons] at h
    have hdvd : p ∣ a * b * c := Dvd.intro _ h.symm
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with hab | hc
    · rcases (Nat.Prime.dvd_mul hp).mp hab with ha | hb
      · obtain ⟨a', rfl⟩ := ha
        have h' : a' * b * c = ps.prod :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h]; ring)
        obtain ⟨as, hl, e0, e1, e2⟩ := exists_distribution ps hps' a' b c h'
        exact ⟨0 :: as, by simp [hl], by simp [sideProd, e0], by simp [sideProd, e1],
          by simp [sideProd, e2]⟩
      · obtain ⟨b', rfl⟩ := hb
        have h' : a * b' * c = ps.prod :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h]; ring)
        obtain ⟨as, hl, e0, e1, e2⟩ := exists_distribution ps hps' a b' c h'
        exact ⟨1 :: as, by simp [hl], by simp [sideProd, e0], by simp [sideProd, e1],
          by simp [sideProd, e2]⟩
    · obtain ⟨c', rfl⟩ := hc
      have h' : a * b * c' = ps.prod :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h]; ring)
      obtain ⟨as, hl, e0, e1, e2⟩ := exists_distribution ps hps' a b c' h'
      exact ⟨2 :: as, by simp [hl], by simp [sideProd, e0], by simp [sideProd, e1],
        by simp [sideProd, e2]⟩

/- ### The values of the forms as natural numbers -/

/-- The values `L_j(s,u)` as natural numbers. -/
def vals (s u : ℤ) (t : List (ℤ × ℤ)) : List ℕ := t.map fun mb => (mb.1 * s + mb.2 * u).toNat

/-- The volume `n = ∏ L_j(s,u)`. -/
def vol (s u : ℤ) : ℕ := (vals s u forms).prod

theorem vals_forms (s u : ℤ) : vals s u forms =
    [(1367 * s + 59 * u).toNat, (277 * s + 1 * u).toNat, (87 * s + -1 * u).toNat,
     (107 * s + -1 * u).toNat, (1877 * s + 65 * u).toNat, (193 * s + 1 * u).toNat,
     (238 * s + 1 * u).toNat, (61 * s + -1 * u).toNat, (2273 * s + 71 * u).toNat] := rfl

theorem coProd_cast (k : Fin 3) {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u)
    (h2 : 100 * u ≤ 96 * s) : ∀ (as : List (Fin 3)) (t : List (ℤ × ℤ)), PosForms t →
    ((coProd k as (vals s u t) : ℕ) : ℤ) = termVal k s u as t
  | [], _, _ => by simp [coProd, termVal]
  | _ :: _, [], _ => by simp [coProd, termVal, vals]
  | a :: as, mb :: t, hpos => by
    have hpos' : PosForms t := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ih := coProd_cast k hs h1 h2 as t hpos'
    have hmb := hpos mb (List.mem_cons_self ..)
    have hl := lin_pos hmb.1 hmb.2 hs h1 h2
    have hv : vals s u (mb :: t) = (mb.1 * s + mb.2 * u).toNat :: vals s u t := rfl
    by_cases h : a = k
    · simp only [hv, coProd, termVal, h, if_true]
      exact ih
    · simp only [hv, coProd, termVal, h, if_false, Nat.cast_mul, Int.toNat_of_nonneg hl.le, ih]

/- ### The main theorems -/

theorem not_dvd_three {p q1 q2 q3 : ℕ} (hp : p.Prime) (h1 : q1.Prime) (h2 : q2.Prime)
    (h3 : q3.Prime) (n1 : p ≠ q1) (n2 : p ≠ q2) (n3 : p ≠ q3) : ¬ p ∣ q1 * q2 * q3 := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact n1 ((Nat.prime_dvd_prime_iff_eq hp h1).mp h)
    · exact n2 ((Nat.prime_dvd_prime_iff_eq hp h2).mp h)
  · exact n3 ((Nat.prime_dvd_prime_iff_eq hp h3).mp h)

/-- The columns distribution. -/
def colsA : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2]

/-- Half-surface (as an integer) of a tuple whose sides come from a distribution. -/
theorem surface_of_distribution {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u)
    (h2 : 100 * u ≤ 96 * s) (as : List (Fin 3)) {x y z : ℕ}
    (hx : x = sideProd 0 as (vals s u forms)) (hy : y = sideProd 1 as (vals s u forms))
    (hz : z = sideProd 2 as (vals s u forms)) :
    ((y * z + x * z + x * y : ℕ) : ℤ) = Fval s u as := by
  have c0 := coProd_cast 0 hs h1 h2 as forms posForms_forms
  have c1 := coProd_cast 1 hs h1 h2 as forms posForms_forms
  have c2 := coProd_cast 2 hs h1 h2 as forms posForms_forms
  rw [hx, hy, hz, sideProd_mul_12, sideProd_mul_02, sideProd_mul_01]
  unfold Fval
  push_cast
  rw [c0, c1, c2]

set_option maxHeartbeats 4000000 in
/-- **Main theorem, list form.**  If `1 ≤ s`, `-4.94 s ≤ u ≤ 0.96 s` and the nine values
`L_j(s,u)` are prime, then `n = ∏ L_j(s,u)` has exactly two integral boxes of minimal surface:
there are two distinct minimisers `dR`, `dC`, every minimiser is one of them, `dR` is a
rearrangement of the three row products and `dC` a rearrangement of the three column products. -/
theorem exactly_two_perm {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u)
    (h2 : 100 * u ≤ 96 * s) (hp : ∀ p ∈ vals s u forms, p.Prime) :
    ∃ dR dC : SideTuple (vol s u) 3, dR ≠ dC ∧
      Perm3 (dR 0) (dR 1) (dR 2) (sideProd 0 rowsA (vals s u forms))
        (sideProd 1 rowsA (vals s u forms)) (sideProd 2 rowsA (vals s u forms)) ∧
      Perm3 (dC 0) (dC 1) (dC 2) (sideProd 0 colsA (vals s u forms))
        (sideProd 1 colsA (vals s u forms)) (sideProd 2 colsA (vals s u forms)) ∧
      ∀ d, IsMinimizer d ↔ (d = dR ∨ d = dC) := by
  have hn : 0 < vol s u := List.prod_pos fun p hpm => (hp p hpm).pos
  have hlen : (vals s u forms).length = 9 := rfl
  -- the nine primes
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = (1367 * s + 59 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = (277 * s + 1 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = (87 * s + -1 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p3, p3 = (107 * s + -1 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p4, p4 = (1877 * s + 65 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p5, p5 = (193 * s + 1 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p6, hp6⟩ : ∃ p6, p6 = (238 * s + 1 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p7, hp7⟩ : ∃ p7, p7 = (61 * s + -1 * u).toNat := ⟨_, rfl⟩
  obtain ⟨p8, hp8⟩ : ∃ p8, p8 = (2273 * s + 71 * u).toNat := ⟨_, rfl⟩
  have hps : vals s u forms = [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
    rw [vals_forms, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have q0 : p0.Prime := hp p0 (by simp [hps])
  have q1 : p1.Prime := hp p1 (by simp [hps])
  have q2 : p2.Prime := hp p2 (by simp [hps])
  have q3 : p3.Prime := hp p3 (by simp [hps])
  have q4 : p4.Prime := hp p4 (by simp [hps])
  have q5 : p5.Prime := hp p5 (by simp [hps])
  have q6 : p6.Prime := hp p6 (by simp [hps])
  have q7 : p7.Prime := hp p7 (by simp [hps])
  have q8 : p8.Prime := hp p8 (by simp [hps])
  -- the rows box and the columns box
  have hrows : sideProd 0 rowsA (vals s u forms) * sideProd 1 rowsA (vals s u forms)
      * sideProd 2 rowsA (vals s u forms) = vol s u := by
    simp [vol, hps, sideProd, rowsA]; ring
  have hcols : sideProd 0 colsA (vals s u forms) * sideProd 1 colsA (vals s u forms)
      * sideProd 2 colsA (vals s u forms) = vol s u := by
    simp [vol, hps, sideProd, colsA]; ring
  obtain ⟨dR, hRadm, hRperm⟩ := exists_admissible hn hrows
  obtain ⟨dC, hCadm, hCperm⟩ := exists_admissible hn hcols
  have hRsurf : ((halfSurfaceArea dR : ℕ) : ℤ) = Fval s u rowsA := by
    rw [halfSurface_three, perm3_surface hRperm]
    exact surface_of_distribution hs h1 h2 rowsA rfl rfl rfl
  have hCsurf : ((halfSurfaceArea dC : ℕ) : ℤ) = Fval s u rowsA := by
    rw [halfSurface_three, perm3_surface hCperm,
      surface_of_distribution hs h1 h2 colsA rfl rfl rfl]
    exact special_tie s u colsA (by decide)
  -- every admissible tuple comes from a distribution
  have key : ∀ e : SideTuple (vol s u) 3, IsAdmissible e →
      ∃ as : List (Fin 3), as.length = 9 ∧ (e 0 : ℕ) = sideProd 0 as (vals s u forms) ∧
        (e 1 : ℕ) = sideProd 1 as (vals s u forms) ∧
        (e 2 : ℕ) = sideProd 2 as (vals s u forms) ∧
        ((halfSurfaceArea e : ℕ) : ℤ) = Fval s u as := by
    intro e he
    obtain ⟨-, -, hprod⟩ := (admissible_iff e).mp he
    obtain ⟨as, hl, e0, e1, e2⟩ := exists_distribution (vals s u forms) hp _ _ _ hprod
    refine ⟨as, hl.trans hlen, e0, e1, e2, ?_⟩
    rw [halfSurface_three]
    exact surface_of_distribution hs h1 h2 as e0 e1 e2
  have lower : ∀ e : SideTuple (vol s u) 3, IsAdmissible e →
      Fval s u rowsA ≤ ((halfSurfaceArea e : ℕ) : ℤ) := by
    intro e he
    obtain ⟨as, hl, -, -, -, hsurf⟩ := key e he
    rw [hsurf]
    rcases minimality hs h1 h2 as hl with hsp | hlt
    · exact le_of_eq (special_tie s u as hsp).symm
    · exact le_of_lt hlt
  have hRmin : IsMinimizer dR := by
    refine ⟨hRadm, fun e he => ?_⟩
    have := lower e he
    rw [← hRsurf] at this
    exact_mod_cast this
  have hCmin : IsMinimizer dC := by
    refine ⟨hCadm, fun e he => ?_⟩
    have := lower e he
    rw [← hCsurf] at this
    exact_mod_cast this
  -- the two boxes are different
  have hne : dR ≠ dC := by
    intro heq
    have hmemR := perm3_mem hRperm
    rw [heq] at hmemR
    have ex0 : sideProd 0 rowsA (vals s u forms) = p0 * p1 * p2 := by
      simp [hps, sideProd, rowsA]; ring
    have ec0 : sideProd 0 colsA (vals s u forms) = p0 * p3 * p6 := by
      simp [hps, sideProd, colsA]; ring
    have ec1 : sideProd 1 colsA (vals s u forms) = p1 * p4 * p7 := by
      simp [hps, sideProd, colsA]; ring
    have ec2 : sideProd 2 colsA (vals s u forms) = p2 * p5 * p8 := by
      simp [hps, sideProd, colsA]; ring
    have hmem : p0 * p1 * p2 = p0 * p3 * p6 ∨ p0 * p1 * p2 = p1 * p4 * p7
        ∨ p0 * p1 * p2 = p2 * p5 * p8 := by
      unfold Perm3 at hCperm
      rw [ec0, ec1, ec2] at hCperm
      rw [ex0] at hmemR
      rcases hCperm with h | h | h | h | h | h <;> omega
    rcases hmem with h | h | h
    · have hd : p1 ∣ p0 * p3 * p6 := by
        rw [← h]; exact (dvd_mul_left p1 p0).mul_right p2
      exact not_dvd_three q1 q0 q3 q6 (by omega) (by omega) (by omega) hd
    · have hd : p0 ∣ p1 * p4 * p7 := by
        rw [← h]; exact (dvd_mul_right p0 p1).mul_right p2
      exact not_dvd_three q0 q1 q4 q7 (by omega) (by omega) (by omega) hd
    · have hd : p0 ∣ p2 * p5 * p8 := by
        rw [← h]; exact (dvd_mul_right p0 p1).mul_right p2
      exact not_dvd_three q0 q2 q5 q8 (by omega) (by omega) (by omega) hd
  refine ⟨dR, dC, hne, hRperm, hCperm, fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · -- a minimiser comes from a special distribution, hence is the rows or the columns box
    obtain ⟨as, hl, e0, e1, e2, hsurf⟩ := key d hd.1
    have hle : ((halfSurfaceArea d : ℕ) : ℤ) ≤ Fval s u rowsA := by
      rw [← hRsurf]
      exact_mod_cast hd.2 dR hRadm
    have hsp : as ∈ special := by
      rcases minimality hs h1 h2 as hl with hsp | hlt
      · exact hsp
      · rw [hsurf] at hle; exact absurd hle (not_le.mpr hlt)
    obtain ⟨-, ⟨hd01, hd12⟩, -⟩ := (admissible_iff d).mp hd.1
    obtain ⟨-, ⟨hR01, hR12⟩, -⟩ := (admissible_iff dR).mp hRadm
    obtain ⟨-, ⟨hC01, hC12⟩, -⟩ := (admissible_iff dC).mp hCadm
    have toFun : ∀ d' : SideTuple (vol s u) 3,
        ((d 0 : ℕ) = d' 0 ∧ (d 1 : ℕ) = d' 1 ∧ (d 2 : ℕ) = d' 2) → d = d' := by
      intro d' h
      funext i
      fin_cases i
      · exact Fin.ext h.1
      · exact Fin.ext h.2.1
      · exact Fin.ext h.2.2
    simp only [special, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals solve
      | (left
         apply toFun
         refine sorted_perm_unique ?_ hRperm hd01 hd12 hR01 hR12
         rw [e0, e1, e2]
         simp [Perm3, hps, sideProd, rowsA])
      | (right
         apply toFun
         refine sorted_perm_unique ?_ hCperm hd01 hd12 hC01 hC12
         rw [e0, e1, e2]
         simp [Perm3, hps, sideProd, colsA])
  · rcases hd with rfl | rfl
    · exact hRmin
    · exact hCmin

/-- If `1 ≤ s`, `-4.94 s ≤ u ≤ 0.96 s` and the nine values `L_j(s,u)` are prime, then
`n = ∏ L_j(s,u)` has exactly two integral boxes of minimal surface. -/
theorem exactly_two {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    (hp : ∀ p ∈ vals s u forms, p.Prime) :
    ∃ dR dC : SideTuple (vol s u) 3, dR ≠ dC ∧ ∀ d, IsMinimizer d ↔ (d = dR ∨ d = dC) := by
  obtain ⟨dR, dC, hne, -, -, h⟩ := exactly_two_perm hs h1 h2 hp
  exact ⟨dR, dC, hne, h⟩

/-- In particular the minimiser is not unique. -/
theorem not_unique {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    (hp : ∀ p ∈ vals s u forms, p.Prime) :
    ¬ ∃! d : SideTuple (vol s u) 3, IsMinimizer d := by
  obtain ⟨dR, dC, hne, hiff⟩ := exactly_two hs h1 h2 hp
  rintro ⟨d, -, huniq⟩
  exact hne ((huniq dR ((hiff dR).mpr (Or.inl rfl))).trans
    (huniq dC ((hiff dC).mpr (Or.inr rfl))).symm)

/- ### The volumes are squarefree -/

theorem squarefree_prod_of_nodup_primes : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → l.Nodup →
    Squarefree l.prod
  | [], _, _ => by simp
  | p :: l, hp, hnd => by
    have hpp : p.Prime := hp p (List.mem_cons_self ..)
    have hl : ∀ q ∈ l, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    refine ⟨?_, hpp.prime.squarefree, squarefree_prod_of_nodup_primes l hl hnd.2⟩
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hdvd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hpp.prime).mp hdvd
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hl q hq)).mp hpq
    exact hnd.1 (hpq' ▸ hq)

/-- On the sector the nine values are pairwise distinct. -/
theorem vals_nodup {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s) :
    (vals s u forms).Nodup := by
  rw [vals_forms]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  repeat' constructor
  all_goals omega

/-- The volume of a member of the family is squarefree (a product of nine distinct primes). -/
theorem vol_squarefree {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    (hp : ∀ p ∈ vals s u forms, p.Prime) : Squarefree (vol s u) :=
  squarefree_prod_of_nodup_primes _ hp (vals_nodup hs h1 h2)

/- ### Theorem 2.1 of the paper, with the nine primes as explicit natural numbers -/

/-- **Theorem 2.1 of the paper.**  Let `s ≥ 1` and `u` be integers with `-4.94 s ≤ u ≤ 0.96 s`, and suppose the
nine values

```
1367 s + 59 u    277 s + u       87 s - u
 107 s - u      1877 s + 65 u   193 s + u
 238 s + u        61 s - u     2273 s + 71 u
```

are prime numbers `p11, …, p33`.  Then their product `n` is squarefree, and `n` has exactly two
integral boxes of minimal surface in the sense of
`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`: two distinct minimisers `dR`,
`dC` such that every minimiser is one of them, where `dR` is (a rearrangement of) the triple of
row products and `dC` is (a rearrangement of) the triple of column products.  Since admissible
tuples are sorted, `dR` and `dC` are the sorted row and column triples. -/
theorem main_theorem {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    {p11 p12 p13 p21 p22 p23 p31 p32 p33 : ℕ}
    (e11 : (p11 : ℤ) = 1367 * s + 59 * u) (e12 : (p12 : ℤ) = 277 * s + u)
    (e13 : (p13 : ℤ) = 87 * s - u) (e21 : (p21 : ℤ) = 107 * s - u)
    (e22 : (p22 : ℤ) = 1877 * s + 65 * u) (e23 : (p23 : ℤ) = 193 * s + u)
    (e31 : (p31 : ℤ) = 238 * s + u) (e32 : (p32 : ℤ) = 61 * s - u)
    (e33 : (p33 : ℤ) = 2273 * s + 71 * u)
    (q11 : p11.Prime) (q12 : p12.Prime) (q13 : p13.Prime) (q21 : p21.Prime) (q22 : p22.Prime)
    (q23 : p23.Prime) (q31 : p31.Prime) (q32 : p32.Prime) (q33 : p33.Prime) :
    Squarefree (p11 * p12 * p13 * p21 * p22 * p23 * p31 * p32 * p33) ∧
    ∃ dR dC : SideTuple (p11 * p12 * p13 * p21 * p22 * p23 * p31 * p32 * p33) 3,
      dR ≠ dC ∧
      Perm3 (dR 0) (dR 1) (dR 2) (p11 * p12 * p13) (p21 * p22 * p23) (p31 * p32 * p33) ∧
      Perm3 (dC 0) (dC 1) (dC 2) (p11 * p21 * p31) (p12 * p22 * p32) (p13 * p23 * p33) ∧
      ∀ d, IsMinimizer d ↔ (d = dR ∨ d = dC) := by
  have t11 : (1367 * s + 59 * u).toNat = p11 := by rw [← e11]; exact Int.toNat_natCast p11
  have t12 : (277 * s + 1 * u).toNat = p12 := by
    rw [show (277 * s + 1 * u) = (p12 : ℤ) by rw [e12]; ring]; exact Int.toNat_natCast p12
  have t13 : (87 * s + -1 * u).toNat = p13 := by
    rw [show (87 * s + -1 * u) = (p13 : ℤ) by rw [e13]; ring]; exact Int.toNat_natCast p13
  have t21 : (107 * s + -1 * u).toNat = p21 := by
    rw [show (107 * s + -1 * u) = (p21 : ℤ) by rw [e21]; ring]; exact Int.toNat_natCast p21
  have t22 : (1877 * s + 65 * u).toNat = p22 := by rw [← e22]; exact Int.toNat_natCast p22
  have t23 : (193 * s + 1 * u).toNat = p23 := by
    rw [show (193 * s + 1 * u) = (p23 : ℤ) by rw [e23]; ring]; exact Int.toNat_natCast p23
  have t31 : (238 * s + 1 * u).toNat = p31 := by
    rw [show (238 * s + 1 * u) = (p31 : ℤ) by rw [e31]; ring]; exact Int.toNat_natCast p31
  have t32 : (61 * s + -1 * u).toNat = p32 := by
    rw [show (61 * s + -1 * u) = (p32 : ℤ) by rw [e32]; ring]; exact Int.toNat_natCast p32
  have t33 : (2273 * s + 71 * u).toNat = p33 := by rw [← e33]; exact Int.toNat_natCast p33
  have hv : vals s u forms = [p11, p12, p13, p21, p22, p23, p31, p32, p33] := by
    rw [vals_forms, t11, t12, t13, t21, t22, t23, t31, t32, t33]
  have hprimes : ∀ p ∈ vals s u forms, p.Prime := by
    rw [hv]
    intro p hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hvol : vol s u = p11 * p12 * p13 * p21 * p22 * p23 * p31 * p32 * p33 := by
    unfold vol
    rw [hv]
    simp only [List.prod_cons, List.prod_nil]
    ring
  have r0 : sideProd 0 rowsA (vals s u forms) = p11 * p12 * p13 := by
    rw [hv]; simp [sideProd, rowsA]; ring
  have r1 : sideProd 1 rowsA (vals s u forms) = p21 * p22 * p23 := by
    rw [hv]; simp [sideProd, rowsA]; ring
  have r2 : sideProd 2 rowsA (vals s u forms) = p31 * p32 * p33 := by
    rw [hv]; simp [sideProd, rowsA]; ring
  have c0 : sideProd 0 colsA (vals s u forms) = p11 * p21 * p31 := by
    rw [hv]; simp [sideProd, colsA]; ring
  have c1 : sideProd 1 colsA (vals s u forms) = p12 * p22 * p32 := by
    rw [hv]; simp [sideProd, colsA]; ring
  have c2 : sideProd 2 colsA (vals s u forms) = p13 * p23 * p33 := by
    rw [hv]; simp [sideProd, colsA]; ring
  have hsq := vol_squarefree hs h1 h2 hprimes
  obtain ⟨dR, dC, hne, hR, hC, hiff⟩ := exactly_two_perm hs h1 h2 hprimes
  rw [r0, r1, r2] at hR
  rw [c0, c1, c2] at hC
  rw [← hvol]
  exact ⟨hsq, dR, dC, hne, hR, hC, hiff⟩

/- ### The smallest member of the family and the statement of the repository -/

theorem vals_282 : vals 282 (-275) forms
    = [369269, 77839, 24809, 30449, 511439, 54151, 66841, 17477, 621461] := by
  decide

theorem primes_282 : ∀ p ∈ vals 282 (-275) forms, p.Prime := by
  rw [vals_282]
  intro p hpm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem vol_282 : vol 282 (-275) = 436562491500608696898589560250102453026438043 := by
  unfold vol
  rw [vals_282]
  norm_num

/-- The volume `436562491500608696898589560250102453026438043` (a product of nine distinct
primes) has exactly two integral boxes of minimal surface. -/
theorem not_unique_282 :
    ¬ ∃! d : SideTuple 436562491500608696898589560250102453026438043 3, IsMinimizer d := by
  rw [← vol_282]
  exact not_unique (by norm_num) (by norm_num) (by norm_num) primes_282

/-- The negation of `Arxiv.«2602.02349».minimum_surface_box_unique`
(google-deepmind/formal-conjectures, `FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`). -/
theorem minimum_surface_box_unique_false :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d) := by
  intro h
  exact not_unique_282 (h _ (by norm_num) 3 (by norm_num))

/-- The same statement, with the proposition taken verbatim from the repository: the type of
`Arxiv.«2602.02349».minimum_surface_box_unique` (stated there with `sorry`) is false.
Only the *type* of the repository theorem is used, not its (missing) proof. -/
theorem repo_statement_false : ¬ type_of% @Arxiv.«2602.02349».minimum_surface_box_unique :=
  minimum_surface_box_unique_false

end BoxFamily
