import GridHP.Extremal

/-!
# Theorem 1 with orderings given as lists

This module was written by the model instance that audited the formal statements (its file
`Scratch5.lean`; see the directory `audit/lean` of the experiment). It is included unchanged except
for this comment.

`lengths n` is the set of lengths of all orderings of the box, where an ordering is given in the
most naive way: a list without repetitions that contains every vertex (`lengths_eq_lengthsList`,
`exact_formula_lists`).
-/

open GridHP Finset

namespace Audit

variable {α : Type*}

/-- the length of a sequence given as a list: the sum of `f` over consecutive pairs -/
def listLen (f : α → α → ℤ) : List α → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: l => f a b + listLen f (b :: l)

theorem listLen_ofFn (f : α → α → ℤ) : ∀ (m : ℕ) (p : Fin (m + 1) → α),
    listLen f (List.ofFn p) = ∑ t : Fin m, f (p t.castSucc) (p t.succ)
  | 0, p => by
      simp [List.ofFn_succ, listLen]
  | m + 1, p => by
      have ih := listLen_ofFn f m (fun i => p i.succ)
      have e' : List.ofFn (fun i : Fin (m + 1) => p i.succ)
          = p (Fin.succ 0) :: List.ofFn (fun i : Fin m => p i.succ.succ) := by
        rw [List.ofFn_succ]
      have e : List.ofFn p = p 0 :: p (Fin.succ 0) :: List.ofFn (fun i : Fin m => p i.succ.succ) := by
        rw [List.ofFn_succ, e']
      rw [e, listLen, ← e', ih, Fin.sum_univ_succ]
      simp

/-- the set of lengths of all orderings, an ordering being a duplicate-free list of all vertices -/
def lengthsList {r : ℕ} (n : Fin r → ℕ) : Set ℤ :=
  {L | ∃ l : List (∀ i, Fin (n i)), l.Nodup ∧ (∀ v, v ∈ l) ∧ L = listLen (dist1 n) l}

theorem lengths_eq_lengthsList {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, 0 < n i) :
    lengths n = lengthsList n := by
  ext L
  constructor
  · rintro ⟨m, p, hp, rfl⟩
    refine ⟨List.ofFn p, List.nodup_ofFn.mpr hp.injective, fun v => ?_, (listLen_ofFn _ m p).symm⟩
    obtain ⟨t, rfl⟩ := hp.surjective v
    exact List.mem_ofFn.mpr ⟨t, rfl⟩
  · rintro ⟨l, hnd, hall, rfl⟩
    cases l with
    | nil => exact absurd (hall fun i => ⟨0, hn i⟩) List.not_mem_nil
    | cons a l' =>
      refine ⟨l'.length, (a :: l').get, ⟨?_, ?_⟩, ?_⟩
      · exact List.nodup_iff_injective_get.mp hnd
      · intro v
        obtain ⟨t, ht⟩ := List.mem_iff_get.mp (hall v)
        exact ⟨t, ht⟩
      · rw [← listLen_ofFn, List.ofFn_get]

/-- Theorem 1 of the note, with orderings as lists -/
theorem exact_formula_lists {r : ℕ} (n : Fin r → ℕ) (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) :
    IsGreatest (lengthsList n) ((S n : ℤ) - excess n) := by
  rw [← lengths_eq_lengthsList n fun i => lt_of_lt_of_le two_pos (hn i)]
  exact exact_formula n hr hn

end Audit

#print axioms Audit.exact_formula_lists
