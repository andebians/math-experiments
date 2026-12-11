import GridHP.Reps

/-!
# Chains of representatives

`RepChain os R`: `R` is a `wa`-chain containing exactly one vertex of every antipodal pair of
non-central vertices of the all-odd box `os`.
-/

namespace GridHP.LM

/-- one step of the recursion: the levels `x > 0` as fibres over a `wa`-path through the whole
smaller box, followed by the level `x = 0` over the representatives `Q` of the smaller box -/
def stepR (n : ℕ) (c : V) (R Q : List V) : List V :=
  fib (pos n) (R.map neg ++ [c] ++ Q.reverse) ++ Q.map (fun v => (0 : ℤ) :: v)

structure RepChain (os : List ℕ) (R : List V) : Prop where
  chain : R.IsChain wa
  allpos : ∀ r ∈ R, posv r
  mem : ∀ r ∈ R, r ∈ verts os
  nodup : R.Nodup
  card : 2 * R.length + 1 = (verts os).length

theorem RepChain.step {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {os : List ℕ} (hos : ∀ m ∈ os, Odd m)
    {R Q : List V} (hR : RepChain os R) (hQc : Q.IsChain wa) (hQp : Q.Perm R) :
    RepChain (n :: os) (stepR n (zeros os) R Q) := by
  have hlen : ∀ r ∈ R, r.length = os.length := fun r hr => length_of_mem_verts (hR.mem r hr)
  have hlenQ : ∀ r ∈ Q, r.length = os.length := fun r hr => hlen r (hQp.mem_iff.mp hr)
  have hQnd : Q.Nodup := hQp.nodup_iff.mpr hR.nodup
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- chain
    have hA : (R.map neg ++ [zeros os] ++ Q.reverse).IsChain wa := by
      refine List.IsChain.append (List.IsChain.append ?_ (List.isChain_singleton _) ?_) ?_ ?_
      · rw [List.isChain_map]; exact hR.chain.imp (fun a b h => wa_neg_neg.mpr h)
      · intro a ha b hb
        simp at hb; subst hb
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_mem_getLast? ha)
        exact wa_zeros_right (by simp [hlen r hr])
      · rw [List.isChain_reverse]; exact hQc.imp (fun a b h => wa_symm h)
      · intro a ha b hb
        simp at ha; subst ha
        have hb' := List.mem_of_mem_head? hb
        exact wa_zeros_left (hlenQ b (by simpa using hb'))
    unfold stepR
    refine List.IsChain.append (isChain_fib (pos_all_nonneg (by omega)) hA) ?_ ?_
    · rw [List.isChain_map]
      exact hQc.imp (fun a b h => (wa_cons 0 0 a b).mpr ⟨by simp, h⟩)
    · intro a ha b hb
      cases Q with
      | nil => simp at hb
      | cons q Q' =>
          simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          rw [List.reverse_cons, ← List.append_assoc, getLast?_fib_concat (pos_ne_nil n),
            getLast?_pos] at ha
          simp at ha; subst ha
          exact (wa_cons _ _ _ _).mpr ⟨by simp, wa_refl q⟩
  · -- positivity
    intro w hw
    unfold stepR at hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨z, _, x, hx, rfl⟩ := mem_fib.mp h
      exact Or.inl (pos_pos (by omega) hx)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl, hR.allpos q (hQp.mem_iff.mp hq)⟩
  · -- membership
    intro w hw
    unfold stepR at hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨z, hz, x, hx, rfl⟩ := mem_fib.mp h
      refine mem_verts_cons.mpr ⟨x, pos_mem_coords (by omega) hx, z, ?_, rfl⟩
      simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse] at hz
      rcases hz with (⟨r, hr, rfl⟩ | rfl) | hq
      · exact neg_mem_verts (hR.mem r hr)
      · exact zeros_mem_verts hos
      · exact hR.mem z (hQp.mem_iff.mp hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact mem_verts_cons.mpr ⟨0, zero_mem_coords hn, q, hR.mem q (hQp.mem_iff.mp hq), rfl⟩
  · -- nodup
    unfold stepR
    rw [List.nodup_append]
    refine ⟨nodup_fib (nodup_pos n) ?_, hQnd.map (fun a b h => by simpa using h), ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hR.nodup.map neg_injective, by simp, ?_⟩, List.nodup_reverse.mpr hQnd, ?_⟩
      · intro a ha b hb heq
        rw [List.mem_singleton] at hb
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        have h2 : r = zeros os := by
          have := congrArg neg (heq.trans hb); simpa using this
        exact not_posv_zeros os (h2 ▸ hR.allpos r hr)
      · intro a ha b hb heq
        subst heq
        have hbR : a ∈ R := hQp.mem_iff.mp (by simpa using hb)
        rcases List.mem_append.mp ha with h | h
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
          exact posv_neg (hR.allpos r hr) (hR.allpos _ hbR)
        · rw [List.mem_singleton] at h
          exact not_posv_zeros os (h ▸ hR.allpos _ hbR)
    · intro a ha b hb heq
      subst heq
      obtain ⟨z, _, x, hx, rfl⟩ := mem_fib.mp ha
      obtain ⟨q, _, h⟩ := List.mem_map.mp hb
      have := pos_pos (n := n) (by omega) hx
      injection h with h1 _
      omega
  · -- cardinality
    unfold stepR
    have h1 := hR.card
    have h2 := hQp.length_eq
    obtain ⟨g, rfl⟩ := hn
    have h3 : (pos (2 * g + 1)).length = g := by rw [length_pos (by omega)]; omega
    rw [length_verts] at h1 ⊢
    simp only [List.length_append, length_fib, List.length_map, List.length_reverse,
      List.length_cons, List.length_nil, List.prod_cons, h3, h2]
    rw [← h1]; ring

/-- representatives of the antipodal pairs of an all-odd box; the last one has weight `2` -/
def reps : List ℕ → List V
  | [] => []
  | n :: os => stepR n (zeros os) (reps os) (reps os)

/-- a second chain of representatives, whose last vertex is loss-free with its first -/
def reps' (n : ℕ) (os : List ℕ) : List V := stepR n (zeros os) (reps os) (reps os).reverse

theorem repChain_nil : RepChain [] [] :=
  ⟨List.isChain_nil, by simp, by simp, List.nodup_nil, by simp [verts]⟩

theorem repChain_reps : ∀ {os : List ℕ}, (∀ n ∈ os, Odd n ∧ 3 ≤ n) → RepChain os (reps os)
  | [], _ => repChain_nil
  | n :: os, h => by
      have h' : ∀ m ∈ os, Odd m ∧ 3 ≤ m := fun m hm => h m (by simp [hm])
      have ih := repChain_reps h'
      exact RepChain.step (h n (by simp)).1 (h n (by simp)).2 (fun m hm => (h' m hm).1) ih
        ih.chain (List.Perm.refl _)

theorem repChain_reps' {n : ℕ} {os : List ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (h : ∀ m ∈ os, Odd m ∧ 3 ≤ m) : RepChain (n :: os) (reps' n os) := by
  have ih := repChain_reps h
  exact RepChain.step hn hn3 (fun m hm => (h m hm).1) ih
    (by rw [List.isChain_reverse]; exact ih.chain.imp (fun a b h => wa_symm h))
    (List.reverse_perm _)

end GridHP.LM
