import GridHP.Extremal

/-!
# Condition (E2) in terms of consecutive vertices (added in version 3 of the note)

Theorem 10 (a) of the note states condition (E2) in two equivalent forms: exactly `2 ^ (k - 1) - 1`
steps of the ordering join vertices of different classes; equivalently, for every class the
vertices of this class are consecutive in the ordering.  `GridHP.optimal_iff_even` uses the first
form.  This module proves

* `card_image_eq_iff`: a sequence that takes `c` distinct values changes value at least `c - 1`
  times (`GridHP.card_image_le_changes`), and exactly `c - 1` times if and only if every value is
  taken on consecutive indices;
* `card_classes_eq`: there are exactly `2 ^ (k - 1)` classes (`GridHP.card_classes` is the lower
  bound);
* `changes_eq_iff_consecutive`: for every ordering, the two forms of (E2) are equivalent;
* `optimal_iff_even_consecutive`: Theorem 10 (a) with (E2) in the second form.
-/

open Finset

namespace GridHP

/-- Every index ends a run of equal values that starts at `0` or right after a change of value. -/
theorem run_start {α : Type*} (m : ℕ) (g : Fin (m + 1) → α) (x : Fin (m + 1)) :
    ∃ y : Fin (m + 1), y ≤ x ∧ (∀ z, y ≤ z → z ≤ x → g z = g x) ∧
      (y = 0 ∨ ∃ c : Fin m, y = c.succ ∧ g c.castSucc ≠ g c.succ) := by
  induction x using Fin.induction with
  | zero => exact ⟨0, le_rfl, fun z h1 h2 => by rw [le_antisymm h2 h1], Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨y, hy, hconst, hstart⟩ := ih
    by_cases h : g t.castSucc = g t.succ
    · refine ⟨y, hy.trans (Fin.castSucc_le_succ t), fun z h1 h2 => ?_, hstart⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · rfl
      · rw [hconst z h1 (Fin.le_castSucc_iff.mpr hlt), h]
    · exact ⟨t.succ, le_rfl, fun z h1 h2 => by rw [le_antisymm h2 h1], Or.inr ⟨t, rfl, h⟩⟩

/-- A sequence takes exactly `1 + (number of changes of value)` distinct values if and only if
each value is taken on consecutive indices. -/
theorem card_image_eq_iff {α : Type*} [DecidableEq α] (m : ℕ) (g : Fin (m + 1) → α) :
    (univ.image g).card = 1 + (univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).card ↔
      ∀ s t u : Fin (m + 1), s ≤ t → t ≤ u → g s = g u → g t = g s := by
  set C := univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ with hC
  have hmemC : ∀ t : Fin m, t ∈ C ↔ g t.castSucc ≠ g t.succ := fun t => by simp [hC]
  have himg : univ.image g = insert (g 0) (C.image fun t : Fin m => g t.succ) := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, hconst, hstart⟩ := run_start m g s
      rw [← hconst y le_rfl hy]
      rcases hstart with rfl | ⟨c, rfl, hc⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, (hmemC c).mpr hc, rfl⟩)
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact Finset.mem_image_of_mem g (Finset.mem_univ 0)
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  rw [himg]
  constructor
  · intro hcard s t u hst htu hsu
    have hA : g 0 ∉ C.image fun t : Fin m => g t.succ := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem] at hcard
      have := Finset.card_image_le (s := C) (f := fun t : Fin m => g t.succ)
      omega
    have hB : Set.InjOn (fun t : Fin m => g t.succ) C := by
      rw [Finset.card_insert_of_notMem hA] at hcard
      exact Finset.injOn_of_card_image_eq (by omega)
    by_contra hne
    obtain ⟨y, hyu, hyc, hys⟩ := run_start m g u
    have hty : t < y := by
      by_contra hle
      exact hne ((hyc t (not_lt.mp hle) htu).trans hsu.symm)
    rcases hys with rfl | ⟨c, rfl, hc⟩
    · simp at hty
    obtain ⟨y', hys', hyc', hys''⟩ := run_start m g s
    rcases hys'' with rfl | ⟨c', rfl, hc'⟩
    · apply hA
      refine Finset.mem_image.mpr ⟨c, (hmemC c).mpr hc, ?_⟩
      show g c.succ = g 0
      rw [hyc c.succ le_rfl hyu, ← hsu, hyc' 0 le_rfl hys']
    · have hcc : c' = c := hB ((hmemC c').mpr hc') ((hmemC c).mpr hc)
        (show g c'.succ = g c.succ by
          rw [hyc' c'.succ le_rfl hys', hyc c.succ le_rfl hyu, hsu])
      subst hcc
      exact absurd (lt_of_le_of_lt (hys'.trans hst) hty) (lt_irrefl _)
  · intro hint
    have hA : g 0 ∉ C.image fun t : Fin m => g t.succ := by
      intro hmem
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      have heq' : g t.succ = g 0 := heq
      apply (hmemC t).mp ht
      rw [hint 0 t.castSucc t.succ (Fin.zero_le _) (Fin.castSucc_le_succ t) heq'.symm, heq']
    have key : ∀ t1 t2 : Fin m, t2 ∈ C → t1 < t2 → g t1.succ ≠ g t2.succ := by
      intro t1 t2 ht2 hlt heq
      apply (hmemC t2).mp ht2
      rw [hint t1.succ t2.castSucc t2.succ (Fin.succ_le_castSucc_iff.mpr hlt)
        (Fin.castSucc_le_succ t2) heq, heq]
    have hB : Set.InjOn (fun t : Fin m => g t.succ) C := by
      intro t1 ht1 t2 ht2 heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key t1 t2 ht2 hlt heq
      · exact key t2 t1 ht1 hlt heq.symm
    rw [Finset.card_insert_of_notMem hA, Finset.card_image_of_injOn hB]
    omega

variable {r : ℕ} (n : Fin r → ℕ)

/-- There are exactly `2 ^ (k - 1)` classes. -/
theorem card_classes_eq (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0)) :
    (univ.image (cls n i0)).card = 2 ^ ((E n).card - 1) := by
  apply le_antisymm ?_ (card_classes n hn i0 hi0)
  have hcard : ((E n).erase i0).powerset.card = 2 ^ ((E n).card - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (by simp [E, hi0])]
  rw [← hcard]
  calc (univ.image (cls n i0)).card
      ≤ (((E n).erase i0).powerset.image
          fun (T : Finset (Fin r)) (i : Fin r) => decide (i ∈ T)).card := by
        apply Finset.card_le_card
        intro c hc
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_image.mpr ⟨((E n).erase i0).filter
          fun i => xor (decide (0 < X n i v)) (decide (0 < X n i0 v)) = true, ?_, ?_⟩
        · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        · funext i
          by_cases hi : i = i0
          · subst hi
            simp [cls]
          · by_cases hev : Even (n i)
            · by_cases ha : 0 < X n i v <;> by_cases hb : 0 < X n i0 v
              all_goals simp [cls, E, hev, hi, ha, hb]
              all_goals omega
            · simp [cls, E, hev]
    _ ≤ ((E n).erase i0).powerset.card := Finset.card_image_le

/-- Along an ordering, the classes that occur are all classes. -/
theorem image_cls_comp (i0 : Fin r) (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i))
    (hp : Function.Bijective p) :
    (univ.image fun t => cls n i0 (p t)) = univ.image (cls n i0) := by
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨p t, rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨t, rfl⟩ := hp.2 v
    exact ⟨t, rfl⟩

/-- The two forms of (E2) are equivalent for every ordering. -/
theorem changes_eq_iff_consecutive (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    (univ.filter fun t : Fin m => cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card
        = 2 ^ ((E n).card - 1) - 1 ↔
      ∀ s t u : Fin (m + 1), s ≤ t → t ≤ u → cls n i0 (p s) = cls n i0 (p u) →
        cls n i0 (p t) = cls n i0 (p s) := by
  have h := card_image_eq_iff m fun t => cls n i0 (p t)
  rw [image_cls_comp n i0 m p hp, card_classes_eq n hn i0 hi0] at h
  rw [← h]
  have hpos : 1 ≤ 2 ^ ((E n).card - 1) := Nat.one_le_two_pow
  omega

/-- **Theorem 10 (a)** with (E2) in the form "the vertices of each class are consecutive". -/
theorem optimal_iff_even_consecutive (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0))
    (hex : ¬ (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n ↔
      W n (p 0) = (E n).card ∧ W n (p (Fin.last m)) = (E n).card ∧
      (∀ t : Fin m, cls n i0 (p t.castSucc) = cls n i0 (p t.succ) →
          loss2 n (p t.castSucc) (p t.succ) = 0) ∧
      (∀ t : Fin m, cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) →
          loss2 n (p t.castSucc) (p t.succ) = 2) ∧
      (∀ s t u : Fin (m + 1), s ≤ t → t ≤ u → cls n i0 (p s) = cls n i0 (p u) →
          cls n i0 (p t) = cls n i0 (p s)) := by
  rw [optimal_iff_even n hn i0 hi0 hex m p hp, changes_eq_iff_consecutive n hn i0 hi0 m p hp]

end GridHP
