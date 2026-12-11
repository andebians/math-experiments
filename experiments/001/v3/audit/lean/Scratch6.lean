import GridHP.Extremal

/-!
Audit scratch file 6: the orderings of Remark 11 in the revised note
(gridhp.tex sha256 e64da5e5e5519c79...), all in the box 2 x 4, evaluated with the
Lean definitions `dist1`, `W`, `cls`, `loss2`, `S`, `excess` (helpers copied from Scratch4.lean).
-/

open GridHP Finset

/-- all coordinate vectors (from 0) of the box with the given sides -/
def allCoords : List ℕ → List (List ℕ)
  | [] => [[]]
  | s :: ss => (List.range s).flatMap fun x => (allCoords ss).map (x :: ·)

/-- the vertex with the given coordinates (from 0) -/
def mkV (sides : List ℕ) (h : ∀ i : Fin sides.length, 0 < sides.get i) (c : List ℕ) :
    ∀ i : Fin sides.length, Fin (sides.get i) :=
  fun i => ⟨c.getD i.val 0 % sides.get i, Nat.mod_lt _ (h i)⟩

/-- the two sides of `optimal_iff_even` evaluated on a table of vertices -/
def reportEven (sides : List ℕ) (h : ∀ i : Fin sides.length, 0 < sides.get i)
    (i0 : Fin sides.length) (table : List (List ℕ)) : String :=
  let n : Fin sides.length → ℕ := sides.get
  let m := table.length - 1
  let p : Fin (m + 1) → ∀ i, Fin (n i) := fun t => mkV sides h (table.getD t.val [])
  let len : ℤ := ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
  let lhs := decide (len = (S n : ℤ) - excess n)
  let e1 := decide (W n (p 0) = (E n).card ∧ W n (p (Fin.last m)) = (E n).card)
  let e3 := decide (∀ t : Fin m, cls n i0 (p t.castSucc) = cls n i0 (p t.succ) →
    loss2 n (p t.castSucc) (p t.succ) = 0)
  let e4 := decide (∀ t : Fin m, cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) →
    loss2 n (p t.castSucc) (p t.succ) = 2)
  let cnt := (univ.filter fun t : Fin m => cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card
  let e2 := decide (cnt = 2 ^ ((E n).card - 1) - 1)
  let losses := (List.finRange m).map fun t => loss2 n (p t.castSucc) (p t.succ)
  let inj := decide (table.Nodup ∧ table.length = (allCoords sides).length ∧
    ∀ c ∈ table, c ∈ allCoords sides)
  s!"sides={sides} ordering-of-all-vertices={inj} length={len} S-excess={(S n : ℤ) - excess n} optimal={lhs} | E1={e1} E2={e2} (class changes: {cnt}, required {2 ^ ((E n).card - 1) - 1}) E3={e3} E4={e4} | loss2 per step: {losses}"

-- (11,23,12,24,13,21,14,22)
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[0, 0], [1, 2], [0, 1], [1, 3], [0, 2], [1, 0], [0, 3], [1, 1]])
#eval IO.println (reportEven [2,4] (by decide) ⟨1, by decide⟩ [[0, 0], [1, 2], [0, 1], [1, 3], [0, 2], [1, 0], [0, 3], [1, 1]])
-- (12,13,11,14,21,24,22,23)
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[0, 1], [0, 2], [0, 0], [0, 3], [1, 0], [1, 3], [1, 1], [1, 2]])
#eval IO.println (reportEven [2,4] (by decide) ⟨1, by decide⟩ [[0, 1], [0, 2], [0, 0], [0, 3], [1, 0], [1, 3], [1, 1], [1, 2]])
-- (12,11,23,24,13,14,21,22)
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[0, 1], [0, 0], [1, 2], [1, 3], [0, 2], [0, 3], [1, 0], [1, 1]])
#eval IO.println (reportEven [2,4] (by decide) ⟨1, by decide⟩ [[0, 1], [0, 0], [1, 2], [1, 3], [0, 2], [0, 3], [1, 0], [1, 1]])
-- (23,12,24,11,21,14,22,13)
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [1, 0], [0, 3], [1, 1], [0, 2]])
#eval IO.println (reportEven [2,4] (by decide) ⟨1, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [1, 0], [0, 3], [1, 1], [0, 2]])
-- (23,12,24,11,14,21,13,22)
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [0, 3], [1, 0], [0, 2], [1, 1]])
#eval IO.println (reportEven [2,4] (by decide) ⟨1, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [0, 3], [1, 0], [0, 2], [1, 1]])

-- the step 11 -> 14 of the optimal ordering joins two corners: weights and loss2
#eval (W [2,4].get (mkV [2,4] (by decide) [0,0]), W [2,4].get (mkV [2,4] (by decide) [0,3]),
  loss2 [2,4].get (mkV [2,4] (by decide) [0,0]) (mkV [2,4] (by decide) [0,3]))
-- k = 1: only one class (all `cls` values equal), here in the boxes 4 x 3 and 2 x 5
#eval ((allCoords [4,3]).map fun c =>
  (List.finRange 2).map (cls [4,3].get ⟨0, by decide⟩ (mkV [4,3] (by decide) c))).eraseDups
#eval ((allCoords [2,5]).map fun c =>
  (List.finRange 2).map (cls [2,5].get ⟨0, by decide⟩ (mkV [2,5] (by decide) c))).eraseDups
-- in a hypercube every vertex is central: W = k for all vertices of 2 x 2 x 2
#eval ((allCoords [2,2,2]).map fun c => W [2,2,2].get (mkV [2,2,2] (by decide) c)).eraseDups
