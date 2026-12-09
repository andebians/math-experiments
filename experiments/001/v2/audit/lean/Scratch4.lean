import GridHP.Extremal

/-!
Audit scratch file 4: evaluation of the Lean definitions on concrete orderings and boxes
(the examples of the note; tables for an external comparison with the definitions of the note).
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

/-- everything the Lean definitions say about one box, as JSON -/
def dump (sides : List ℕ) (h : ∀ i : Fin sides.length, 0 < sides.get i) : String :=
  let n : Fin sides.length → ℕ := sides.get
  let cs := allCoords sides
  let vs := cs.map (mkV sides h)
  let idx := List.finRange sides.length
  let i0 : Option (Fin sides.length) := idx.find? fun i => decide (Even (n i))
  let ws := vs.map (W n)
  let xs := vs.map fun v => idx.map fun i => X n i v
  let cl := match i0 with
    | some i0 => vs.map fun v => idx.map fun i => cls n i0 v i
    | none => []
  let ds := vs.map fun u => vs.map fun v => dist1 n u v
  let ls := vs.map fun u => vs.map fun v => loss2 n u v
  s!"\{\"sides\": {sides}, \"S\": {S n}, \"excess\": {excess n}, \"k\": {(E n).card}, \"coords\": {cs}, \"W\": {ws}, \"X\": {xs}, \"cls\": {cl}, \"dist\": {ds}, \"loss2\": {ls}}"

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

/-- the two sides of `optimal_iff_odd` / `optimal_iff_two_odd` evaluated on a table of vertices -/
def reportSum (sides : List ℕ) (h : ∀ i : Fin sides.length, 0 < sides.get i)
    (table : List (List ℕ)) : String :=
  let n : Fin sides.length → ℕ := sides.get
  let m := table.length - 1
  let p : Fin (m + 1) → ∀ i, Fin (n i) := fun t => mkV sides h (table.getD t.val [])
  let len : ℤ := ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
  let lhs := decide (len = (S n : ℤ) - excess n)
  let ends := W n (p 0) + W n (p (Fin.last m))
  let lossfree := decide (∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0)
  s!"sides={sides} length={len} S-excess={(S n : ℤ) - excess n} optimal={lhs} | W(first)+W(last)={ends} (W first {W n (p 0)}, W last {W n (p (Fin.last m))}) all steps loss-free={lossfree}"

/-! ## Example 9 of the note -/
#eval IO.println (reportSum [3,3] (by decide) [[1, 1], [2, 0], [0, 2], [2, 1], [0, 1], [2, 2], [0, 0], [1, 2], [1, 0]])
#eval IO.println (reportEven [2,3,4] (by decide) ⟨0, by decide⟩ [[1, 1, 2], [0, 2, 0], [1, 0, 3], [0, 2, 1], [1, 0, 2], [0, 1, 0], [1, 1, 3], [0, 1, 1], [1, 2, 3], [0, 0, 0], [1, 2, 2], [0, 0, 1], [0, 2, 2], [1, 0, 1], [0, 2, 3], [1, 0, 0], [0, 1, 2], [1, 1, 0], [0, 1, 3], [1, 2, 1], [0, 0, 2], [1, 2, 0], [0, 0, 3], [1, 1, 1]])
#eval IO.println (reportEven [2,3,4] (by decide) ⟨2, by decide⟩ [[1, 1, 2], [0, 2, 0], [1, 0, 3], [0, 2, 1], [1, 0, 2], [0, 1, 0], [1, 1, 3], [0, 1, 1], [1, 2, 3], [0, 0, 0], [1, 2, 2], [0, 0, 1], [0, 2, 2], [1, 0, 1], [0, 2, 3], [1, 0, 0], [0, 1, 2], [1, 1, 0], [0, 1, 3], [1, 2, 1], [0, 0, 2], [1, 2, 0], [0, 0, 3], [1, 1, 1]])

/-! ## Remark 11 of the note -/
-- path with 4 vertices: (4,2,3,1) "violates only (E1)", (3,4,1,2) "violates only (E3)", length 5 < 7
#eval IO.println (reportEven [4] (by decide) ⟨0, by decide⟩ [[3], [1], [2], [0]])
#eval IO.println (reportEven [4] (by decide) ⟨0, by decide⟩ [[2], [3], [0], [1]])
-- 2 x 2: (22,21,11,12) "violates only (E2)", length 3 < 5
#eval IO.println (reportEven [2,2] (by decide) ⟨0, by decide⟩ [[1, 1], [1, 0], [0, 0], [0, 1]])
#eval IO.println (reportEven [2,2] (by decide) ⟨1, by decide⟩ [[1, 1], [1, 0], [0, 0], [0, 1]])
-- 2 x 4: (23,12,24,11,21,14,22,13) "violates only (E4)", length 19 < 21
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [1, 0], [0, 3], [1, 1], [0, 2]])
-- 2 x 4: (23,12,24,11,14,21,13,22) "is optimal"
#eval IO.println (reportEven [2,4] (by decide) ⟨0, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [0, 3], [1, 0], [0, 2], [1, 1]])
#eval IO.println (reportEven [2,4] (by decide) ⟨1, by decide⟩ [[1, 2], [0, 1], [1, 3], [0, 0], [0, 3], [1, 0], [0, 2], [1, 1]])

/-! ## The path of `Upper.lean` (`tbl234`) -/
#eval IO.println (reportEven [2,3,4] (by decide) ⟨0, by decide⟩
  ((List.finRange 24).map fun t => [(tbl234 t).1.val, (tbl234 t).2.1.val, (tbl234 t).2.2.val]))

/-! ## The formalised constructions, evaluated (list model: doubled centred coordinates,
even sides first) -/
section
open GridHP.LM

/-- back to original coordinates `1 .. n` -/
def orig (ns : List ℕ) (v : V) : List ℤ := List.zipWith (fun (n : ℕ) (x : ℤ) => (x + n + 1) / 2) ns v

#eval reps [3]
#eval reps [5]
#eval reps [3,3]
#eval reps' 3 [3]
#eval reps [3,5]
-- k = 0, box 3 x 3: (0, R(B)^±)
#eval (zeros [3,3] :: pairsA (reps [3,3])).map (orig [3,3])
-- k = 2, box with even sides (2,4) and odd side 3: T_1 = dbl 0 (G(-R, ∅, R))
#eval (dbl 0 (GP [2,4] (zeros [3]) ((reps [3]).map neg) [] (reps [3]))).map (orig [2,4,3])
#eval plen (dbl 0 (GP [2,4] (zeros [3]) ((reps [3]).map neg) [] (reps [3])))
-- 2 x odd: G(-R, ∅, R) for 2 x 5
#eval (GP [2] (zeros [5]) ((reps [5]).map neg) [] (reps [5])).map (orig [2,5])
-- k = 1, q >= 1, not 2 x odd: G(R*, -R*, ∅) for 4 x 3 and 2 x 3 x 3
#eval (GP [4] (zeros [3]) (reps' 3 []) ((reps' 3 []).map neg) []).map (orig [4,3])
#eval (GP [2] (zeros [3,3]) (reps' 3 [3]) ((reps' 3 [3]).map neg) []).map (orig [2,3,3])
#eval fibE [4,6] [[0]]
#eval cost [2] [5]
#eval cost [2,4] [3]
end

/-! ## Tables for the external comparison -/
#eval IO.println ("DUMP " ++ dump [2,3,4] (by decide))
#eval IO.println ("DUMP " ++ dump [4,4] (by decide))
#eval IO.println ("DUMP " ++ dump [3,3] (by decide))
#eval IO.println ("DUMP " ++ dump [2,5] (by decide))
#eval IO.println ("DUMP " ++ dump [5,2] (by decide))
#eval IO.println ("DUMP " ++ dump [3,2,2] (by decide))
#eval IO.println ("DUMP " ++ dump [2,2,5] (by decide))
#eval IO.println ("DUMP " ++ dump [6] (by decide))
#eval IO.println ("DUMP " ++ dump [7] (by decide))
#eval IO.println ("DUMP " ++ dump [3,4,2,2] (by decide))
#eval IO.println ("DUMP " ++ dump [2,2,2,2] (by decide))
#eval IO.println ("DUMP " ++ dump [5,3] (by decide))
#eval IO.println ("DUMP " ++ dump [4,6] (by decide))

/-! ## `S` and `excess` for many boxes (all orders of the sides) -/

/-- all lists of length `len` with entries in `lo .. hi` -/
def lists (lo hi : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | len + 1 => (List.range (hi - lo + 1)).flatMap fun x => (lists lo hi len).map ((x + lo) :: ·)

def se (sides : List ℕ) : String := s!"[{sides}, {S sides.get}, {excess sides.get}]"

#eval IO.println ("SE " ++ toString ((lists 2 9 1 ++ lists 2 9 2 ++ lists 2 9 3 ++ lists 2 7 4 ++ lists 2 4 5 ++ lists 2 3 6
  ++ lists 10 13 1 ++ lists 10 13 2).map se))
