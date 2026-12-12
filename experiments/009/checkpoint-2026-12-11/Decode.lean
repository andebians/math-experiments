import CheckTerms
namespace Bridge

def diffs (xs : List Int) (f : Mask xs → Rat) :=
  (switches xs).map (fun e => f e.2 - f e.1)

def decode : (xs : List Int) → List Rat → Mask xs → Rat
  | [], _, _ => 0
  | _::xs, l, (b,i) =>
    if b then decode xs ((l.drop 2).drop (switches xs).length) i + l.headD 0
    else decode xs ((l.drop 2).take (switches xs).length) i

theorem glue (x y z : Rat) : x-y + (y-z) = x-z := by
  rw [Rat.sub_eq_add_neg,Rat.sub_eq_add_neg,Rat.sub_eq_add_neg,Rat.add_assoc,
    ← Rat.add_assoc (-y),Rat.neg_add_cancel,Rat.zero_add]

theorem read_cube (xs : List Int) (f : Mask xs → Rat) (i : Mask xs) :
    decode xs (diffs xs f) i = f i - f (empty xs) := by
  induction xs with
  | nil => exact (Rat.sub_eq_add_neg (f ()) (f ())).trans (Rat.add_neg_cancel _) |>.symm
  | cons x xs ih =>
    by_cases hx : xs = []
    · subst xs
      obtain ⟨b,i⟩ := i
      cases b
      · exact (Rat.sub_eq_add_neg (f (false,())) (f (false,()))).trans (Rat.add_neg_cancel _) |>.symm
      · exact Rat.zero_add _
    let F := fun (b : Bool) (j : Mask xs) => f (b,j)
    have form : diffs (x::xs) f =
        (F true (empty xs) - F false (empty xs)) :: (F true (top xs) - F false (top xs)) ::
        (diffs xs (F false) ++ diffs xs (F true)) := by
      simp only [diffs,switches,ends,hx,if_false,List.map_cons,List.map_append,List.map_map]
      rfl
    have le : (switches xs).length = (diffs xs (F false)).length := (List.length_map _).symm
    obtain ⟨b,j⟩ := i
    rw [form,decode]
    cases b
    · change decode xs ((diffs xs (F false) ++ diffs xs (F true)).take (switches xs).length) j = _
      rw [le,List.take_left,ih]; rfl
    · change decode xs ((diffs xs (F false) ++ diffs xs (F true)).drop (switches xs).length) j +
        (F true (empty xs) - F false (empty xs)) = _
      rw [le,List.drop_left,ih,glue]; rfl

def readGraph (k : Nat) (l : List Rat) (p : Nodes k) : Rat :=
  decode (A k) (l.tail.take (switches (A k)).length) p.val.1 +
  decode (B k) (l.tail.drop (switches (A k)).length) p.val.2

theorem read_graph {k : Nat} (f : Nodes k → Rat) (p : Nodes k) :
    readGraph k (differences (arcs k) f) p =
      f p - f (armA (A k) (B k) (empty (A k))) := by
  let F := f ∘ armA (A k) (B k)
  let G := f ∘ armB (A k) (B k)
  have form : (differences (arcs k) f).tail = diffs (A k) F ++ diffs (B k) G := by
    simp only [differences,arcs,List.map_cons,List.map_append,List.map_map,List.tail_cons]
    rfl
  have le : (switches (A k)).length = (diffs (A k) F).length := (List.length_map _).symm
  unfold readGraph
  rw [form,le,List.take_left,List.drop_left,read_cube,read_cube]
  rcases p.property with e|e
  · have eq : armB (A k) (B k) p.val.2 = p := Subtype.ext (Prod.ext e.symm rfl)
    rw [e,Rat.sub_eq_add_neg,Rat.add_neg_cancel,Rat.zero_add]
    simp only [G,Function.comp_apply,eq]
    rfl
  · have eq : armA (A k) (B k) p.val.1 = p := Subtype.ext (Prod.ext rfl e.symm)
    rw [e,Rat.sub_eq_add_neg (G _),Rat.add_neg_cancel,Rat.add_zero]
    simp only [F,Function.comp_apply,eq]

def masks : (xs : List Int) → List (Mask xs)
  | [] => [()]
  | _::xs => (masks xs).map (fun i => (false,i)) ++ (masks xs).map (fun i => (true,i))

theorem masks_all (xs : List Int) (i : Mask xs) : i ∈ masks xs := by
  induction xs with
  | nil => exact List.mem_cons_self ..
  | cons x xs ih =>
    obtain ⟨b,i⟩ := i
    rw [masks,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨_,ih i,rfl⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,ih i,rfl⟩)

def nodes (k : Nat) : List (Nodes k) :=
  (masks (A k)).map (armA (A k) (B k)) ++ (masks (B k)).map (armB (A k) (B k))

theorem nodes_all {k : Nat} (p : Nodes k) : p ∈ nodes k := by
  rw [nodes,List.mem_append]
  rcases p.property with e|e
  · exact Or.inr (List.mem_map.mpr ⟨_,masks_all _ p.val.2,Subtype.ext (Prod.ext e.symm rfl)⟩)
  exact Or.inl (List.mem_map.mpr ⟨_,masks_all _ p.val.1,Subtype.ext (Prod.ext rfl e.symm)⟩)

def maskEq : (xs : List Int) → DecidableEq (Mask xs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _::xs => by
    letI := maskEq xs
    exact inferInstanceAs (DecidableEq (Bool × Mask xs))

instance (k : Nat) : DecidableEq (Nodes k) := by
  letI := maskEq (A k)
  letI := maskEq (B k)
  unfold Nodes Vertex
  infer_instance

end Bridge
