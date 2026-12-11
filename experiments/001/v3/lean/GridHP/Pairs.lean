import GridHP.EFib

/-!
# Antipodal pairs and the abstract class path

`pairsA zs = [z₁, -z₁, z₂, -z₂, …]` and `pairsB zs = [-z₁, z₁, -z₂, z₂, …]`.  If consecutive
`z`'s weakly agree, these lists are loss-free paths.
-/

namespace GridHP.LM

def pairsA (zs : List V) : List V := zs.flatMap (fun z => [z, neg z])

def pairsB (zs : List V) : List V := pairsA (zs.map neg)

@[simp] theorem pairsA_nil : pairsA [] = [] := rfl

@[simp] theorem pairsA_cons (z : V) (zs : List V) :
    pairsA (z :: zs) = z :: neg z :: pairsA zs := by simp [pairsA]

theorem pairsA_append (z₁ z₂ : List V) : pairsA (z₁ ++ z₂) = pairsA z₁ ++ pairsA z₂ := by
  simp [pairsA]

theorem neg_eq_iff {u v : V} : neg u = v ↔ u = neg v :=
  ⟨fun h => by rw [← h, neg_neg], fun h => by rw [h, neg_neg]⟩

theorem mem_map_neg {zs : List V} {w : V} : w ∈ zs.map neg ↔ neg w ∈ zs := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    simpa using hz
  · intro h
    exact List.mem_map.mpr ⟨neg w, h, neg_neg w⟩

theorem mem_pairsA : ∀ {zs : List V} {w : V}, w ∈ pairsA zs ↔ w ∈ zs ∨ neg w ∈ zs
  | [], w => by simp
  | z :: zs, w => by
      rw [pairsA_cons, List.mem_cons, List.mem_cons, mem_pairsA (zs := zs), List.mem_cons,
        List.mem_cons, neg_eq_iff]
      tauto

theorem mem_pairsB {zs : List V} {w : V} : w ∈ pairsB zs ↔ w ∈ zs ∨ neg w ∈ zs := by
  unfold pairsB
  rw [mem_pairsA, mem_map_neg, mem_map_neg, neg_neg]
  tauto

theorem length_pairsA : ∀ zs : List V, (pairsA zs).length = 2 * zs.length
  | [] => rfl
  | z :: zs => by
      rw [pairsA_cons, List.length_cons, List.length_cons, length_pairsA zs, List.length_cons]
      ring

theorem length_pairsB (zs : List V) : (pairsB zs).length = 2 * zs.length := by
  simp [pairsB, length_pairsA]

theorem isChain_pairsA : ∀ {zs : List V}, zs.IsChain wa → (pairsA zs).IsChain lf
  | [], _ => by simp
  | [z], _ => by simp [lf_neg_self]
  | z :: z' :: zs, h => by
      rw [List.isChain_cons_cons] at h
      have ih := isChain_pairsA h.2
      simp only [pairsA_cons] at ih ⊢
      exact List.isChain_cons_cons.mpr
        ⟨lf_neg_self z, List.isChain_cons_cons.mpr ⟨lf_neg_left.mpr h.1, ih⟩⟩

theorem isChain_pairsB {zs : List V} (h : zs.IsChain wa) : (pairsB zs).IsChain lf :=
  isChain_pairsA (by rw [List.isChain_map]; exact h.imp (fun a b h => wa_neg_neg.mpr h))

theorem head?_pairsA (zs : List V) : (pairsA zs).head? = zs.head? := by cases zs <;> simp

theorem getLast?_pairsA (zs : List V) : (pairsA zs).getLast? = zs.getLast?.map neg := by
  rcases List.eq_nil_or_concat zs with rfl | ⟨ys, r, rfl⟩
  · simp
  · simp [pairsA_append]

theorem head?_pairsB (zs : List V) : (pairsB zs).head? = zs.head?.map neg := by
  simp [pairsB, head?_pairsA]

theorem getLast?_pairsB (zs : List V) : (pairsB zs).getLast? = zs.getLast? := by
  cases h : zs.getLast? <;> simp [pairsB, getLast?_pairsA, h]

theorem perm_of_nodup_subset {α : Type*} {N P : List α} (hN : N.Nodup) (hsub : N ⊆ P)
    (hlen : P.length ≤ N.length) : N.Perm P :=
  (List.subperm_of_subset hN hsub).perm_of_length_le hlen

theorem nodup_append_neg {Z : List V} (hZ : Z.Nodup) (hp : ∀ z ∈ Z, 0 < cj 0 z) :
    (Z ++ Z.map neg).Nodup := by
  rw [List.nodup_append]
  refine ⟨hZ, hZ.map neg_injective, ?_⟩
  intro a ha b hb hab
  subst hab
  have h1 := hp a ha
  have h2 := hp (neg a) (mem_map_neg.mp hb)
  rw [cj_neg] at h2
  omega

/-! ### The abstract class path -/

/-- `cA`, then pairs (far side first) over `F1 ++ D ++ F2`, then `-cA`, then pairs over `F3` -/
def GPg (cA : V) (F1 D F2 F3 : List V) : List V :=
  cA :: (pairsB (F1 ++ D ++ F2) ++ neg cA :: pairsA F3)

theorem GPg_isChain {cA : V} {F1 D F2 F3 : List V}
    (h1 : F1.IsChain wa) (hD : ∀ d ∈ D, ∀ z ∈ F1 ++ D ++ F2, wa d z)
    (h2 : F2.IsChain wa) (h3 : F3.IsChain wa)
    (hc : ∀ z ∈ F1 ++ D ++ F2 ++ F3, wa cA z)
    (hj : D = [] → ∀ a ∈ F1.getLast?, ∀ b ∈ F2.head?, wa a b) :
    (GPg cA F1 D F2 F3).IsChain lf := by
  have hDc : D.IsChain wa :=
    (List.pairwise_of_forall_mem_list fun a ha b hb => hD a ha b (by simp [hb])).isChain
  have hZ : (F1 ++ D ++ F2).IsChain wa := by
    refine List.IsChain.append (List.IsChain.append h1 hDc ?_) h2 ?_
    · intro a ha b hb
      exact wa_symm (hD b (List.mem_of_mem_head? hb) a
        (by simp [List.mem_of_mem_getLast? ha]))
    · intro a ha b hb
      rcases List.eq_nil_or_concat D with rfl | ⟨D', d, rfl⟩
      · exact hj rfl a (by simpa using ha) b hb
      · have hd : d = a := by simpa using ha
        subst hd
        exact hD d (by simp) b (by simp [List.mem_of_mem_head? hb])
  unfold GPg
  refine List.IsChain.cons (List.IsChain.append (isChain_pairsB hZ)
    (List.IsChain.cons (isChain_pairsA h3) ?_) ?_) ?_
  · intro y hy
    rw [head?_pairsA] at hy
    exact lf_neg_left.mpr (hc y (List.mem_append_right _ (List.mem_of_mem_head? hy)))
  · intro x hx y hy
    rw [getLast?_pairsB] at hx
    simp at hy; subst hy
    exact lf_neg_right.mpr
      (wa_symm (hc x (List.mem_append_left _ (List.mem_of_mem_getLast? hx))))
  · intro y hy
    rw [List.head?_append, head?_pairsB] at hy
    cases hh : (F1 ++ D ++ F2).head? with
    | none =>
        rw [hh] at hy
        simp at hy; subst hy
        exact lf_neg_self cA
    | some z =>
        rw [hh] at hy
        simp at hy; subst hy
        exact lf_neg_right.mpr (hc z (List.mem_append_left _ (List.mem_of_head? hh)))

theorem GPg_perm {cA : V} {F1 D F2 F3 : List V}
    (hnd : (cA :: (F1 ++ D ++ F2 ++ F3)).Nodup)
    (hp : ∀ z ∈ cA :: (F1 ++ D ++ F2 ++ F3), 0 < cj 0 z) :
    ((cA :: (F1 ++ D ++ F2 ++ F3)) ++ (cA :: (F1 ++ D ++ F2 ++ F3)).map neg).Perm
      (GPg cA F1 D F2 F3) := by
  refine perm_of_nodup_subset (nodup_append_neg hnd hp) ?_ ?_
  · intro w hw
    rw [List.mem_append, mem_map_neg] at hw
    unfold GPg
    simp only [List.mem_cons, List.mem_append, mem_pairsA, mem_pairsB, neg_eq_iff] at hw ⊢
    tauto
  · simp only [GPg, List.length_cons, List.length_append, List.length_map, length_pairsA,
      length_pairsB]
    omega

theorem GPg_head? (cA : V) (F1 D F2 F3 : List V) : (GPg cA F1 D F2 F3).head? = some cA := rfl

theorem GPg_getLast? (cA : V) (F1 D F2 F3 : List V) :
    (GPg cA F1 D F2 F3).getLast? = some ((F3.getLast?.map neg).getD (neg cA)) := by
  unfold GPg
  rw [List.getLast?_cons, List.getLast?_append, List.getLast?_cons, getLast?_pairsA]
  cases F3.getLast? <;> simp

end GridHP.LM
