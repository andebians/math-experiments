import GridHP.Doubling

/-!
# Existence of optimal Hamiltonian paths (list model)

For the box with even sides `es` and odd sides `os` (in this order) there is an ordering of all
vertices whose doubled length is `2 ∑ wt - 2 * cost es os`.
-/

namespace GridHP.LM

theorem lf_zeros_left {ns : List ℕ} {v : V} (h : v.length = ns.length) : lf (zeros ns) v := by
  have := lf_neg_left.mpr (wa_zeros_left h)
  rwa [neg_zeros] at this

/-! ### The value of `cost` -/

theorem cost_nil (os : List ℕ) : cost [] os = 1 := by simp [cost]

theorem cost_two_one (n : ℕ) : cost [2] [n] = 2 := by
  unfold cost
  rw [if_neg (by simp), if_pos (by simp)]

theorem cost_one {ne : ℕ} {os : List ℕ} (h : ¬ (ne = 2 ∧ os.length = 1)) : cost [ne] os = 1 := by
  unfold cost
  rw [if_neg (by simp), if_neg (by simpa using h)]
  simp

theorem cost_many {es : List ℕ} (os : List ℕ) (h : 2 ≤ es.length) :
    cost es os = (es.length : ℤ) + 2 ^ (es.length - 1) - 1 := by
  unfold cost
  rw [if_neg (by rintro rfl; simp at h), if_neg (by rintro ⟨rfl, _⟩; simp at h)]

/-! ### The three instances of the class path -/

theorem gpData_std {es os : List ℕ} (hes : ∀ n ∈ es, Even n ∧ 2 ≤ n) (hne : es ≠ [])
    (hos : ∀ n ∈ os, Odd n ∧ 3 ≤ n) : GPData es os ((reps os).map neg) [] (reps os) := by
  have hR := repChain_reps hos
  obtain ⟨f1, f2, f3⟩ := hR.full
  have p : ((reps os).map neg ++ [] ++ reps os).Perm (reps os ++ (reps os).map neg) := by
    rw [List.append_nil]
    exact List.perm_append_comm
  refine ⟨hes, fun n hn => (hos n hn).1, hne, ?_, by simp, hR.chain, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hR.chain.imp (fun a b h => wa_neg_neg.mpr h)
  · intro z hz
    exact f2 z (p.mem_iff.mp hz)
  · exact (List.Perm.cons _ p).nodup_iff.mpr f1
  · rw [p.length_eq]
    exact f3
  · intro _ a _ b hb
    simp at hb

theorem gpData_two {ne n : ℕ} {os : List ℕ} (hne : Even ne ∧ 2 ≤ ne) (hn : Odd n ∧ 3 ≤ n)
    (hos : ∀ m ∈ os, Odd m ∧ 3 ≤ m) (hcase : 4 ≤ ne ∨ os ≠ []) :
    GPData [ne] (n :: os) (reps' n os) ((reps' n os).map neg) [] := by
  have hR := repChain_reps' hn.1 hn.2 hos
  obtain ⟨f1, f2, f3⟩ := hR.full
  refine ⟨by simpa using hne, ?_, by simp, hR.chain, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn.1
    · exact (hos m hm).1
  · rw [List.isChain_map]
    exact hR.chain.imp (fun a b h => wa_neg_neg.mpr h)
  · rw [List.append_nil]
    exact f2
  · rw [List.append_nil]
    exact f1
  · rw [List.append_nil]
    exact f3
  · intro hD
    rcases hcase with h4 | hos'
    · exfalso
      have hl := length_fibE [ne] [zeros (n :: os)] (by simpa using hne.2)
      have hd := congrArg List.length hD
      rw [List.length_dropLast, hl] at hd
      simp at hd
      omega
    · obtain ⟨m, os', rfl⟩ := List.exists_cons_of_ne_nil hos'
      exact reps'_junction (reps_ne_nil m os')

theorem gpData_one {ne : ℕ} (hne : Even ne ∧ 2 ≤ ne) : GPData [ne] [] [] [] [] := by
  refine ⟨by simpa using hne, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp [verts], ?_⟩
  intro _ a ha
  simp at ha

/-- the last vertex of the standard class path -/
theorem last_std (es os : List ℕ) (hes : ∀ n ∈ es, Even n) (hos : ∀ n ∈ os, Odd n ∧ 3 ≤ n)
    (L1 L2 : List V) :
    ∃ t, (GP es (zeros os) L1 L2 (reps os)).getLast? = some t ∧
      (∀ i < es.length, |cj i t| = 1) ∧ (os ≠ [] → wt t = es.length + 2) := by
  cases h : (reps os).getLast? with
  | none =>
      have hnil : reps os = [] := List.getLast?_eq_none_iff.mp h
      refine ⟨neg (ones es ++ zeros os), by rw [hnil]; exact getLast?_GP_nil .., ?_, ?_⟩
      · intro i hi
        rw [cj_neg, cj_ones_append es _ i hi]
        simp
      · intro hos'
        obtain ⟨n, os', rfl⟩ := List.exists_cons_of_ne_nil hos'
        exact absurd hnil (reps_ne_nil n os')
  | some r =>
      refine ⟨neg (ones es ++ r), getLast?_GP_of es hes _ _ _ h, ?_, ?_⟩
      · intro i hi
        rw [cj_neg, cj_ones_append es _ i hi]
        simp
      · intro _
        rw [wt_neg, wt_ones_append, wt_last_reps hos r (Option.mem_def.mpr h)]

/-! ### No even side -/

theorem exists_path_odd (os : List ℕ) (hos : ∀ n ∈ os, Odd n ∧ 3 ≤ n) (hne : os ≠ []) :
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, v ∈ verts os) ∧ l.length = (verts os).length ∧
      plen l = 2 * (l.map wt).sum - 2 := by
  have hR := repChain_reps hos
  obtain ⟨f1, f2, f3⟩ := hR.full
  have hRne : reps os ≠ [] := by
    obtain ⟨n, os', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact reps_ne_nil n os'
  obtain ⟨r, hlastR⟩ : ∃ r, (reps os).getLast? = some r := by
    cases h : (reps os).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hRne
    | some r => exact ⟨r, rfl⟩
  have hwr : wt r = 2 := wt_last_reps hos r (Option.mem_def.mpr hlastR)
  have hperm : (zeros os :: (reps os ++ (reps os).map neg)).Perm
      (zeros os :: pairsA (reps os)) := by
    refine perm_of_nodup_subset f1 ?_ ?_
    · intro w hw
      simp only [List.mem_cons, List.mem_append, mem_pairsA, mem_map_neg] at hw ⊢
      exact hw
    · simp only [List.length_cons, List.length_append, List.length_map, length_pairsA]
      omega
  have hchain : (zeros os :: pairsA (reps os)).IsChain lf := by
    refine List.IsChain.cons (isChain_pairsA hR.chain) ?_
    intro y hy
    rw [head?_pairsA] at hy
    exact lf_zeros_left (length_of_mem_verts (hR.mem y (List.mem_of_mem_head? hy)))
  have hlast : (zeros os :: pairsA (reps os)).getLast? = some (neg r) := by
    rw [List.getLast?_cons, getLast?_pairsA, hlastR]
    rfl
  refine ⟨zeros os :: pairsA (reps os), hperm.nodup_iff.mp f1, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp (hperm.mem_iff.mpr hv) with rfl | hv
    · exact zeros_mem_verts (fun m hm => (hos m hm).1)
    · exact f2 v hv
  · rw [← hperm.length_eq, List.length_cons]
    exact f3
  · rw [plen_of_chain _ hchain (zeros os) (by simp) (neg r) (Option.mem_def.mpr hlast),
      wt_zeros, wt_neg, hwr]
    ring

/-! ### Exactly one even side -/

theorem path_of_gp {ne : ℕ} {os : List ℕ} {L1 L2 Rc : List V} (h : GPData [ne] os L1 L2 Rc)
    {t : V} (ht : (GP [ne] (zeros os) L1 L2 Rc).getLast? = some t) {c : ℤ}
    (hc : 1 + wt t = 2 * c) :
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, v ∈ verts ([ne] ++ os)) ∧
      l.length = (verts ([ne] ++ os)).length ∧ plen l = 2 * (l.map wt).sum - 2 * c := by
  refine ⟨_, h.nodup_GP, h.mem_GP, ?_, ?_⟩
  · rw [h.length_GP, length_verts, length_verts, List.prod_append, prod_even h.heven]
    simp only [List.length_singleton, pow_one]
    ring
  · rw [h.plen_GP ht]
    simp only [List.length_singleton, Nat.cast_one]
    linarith

theorem exists_path_one (ne : ℕ) (os : List ℕ) (hne : Even ne ∧ 2 ≤ ne)
    (hos : ∀ n ∈ os, Odd n ∧ 3 ≤ n) :
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, v ∈ verts ([ne] ++ os)) ∧
      l.length = (verts ([ne] ++ os)).length ∧
      plen l = 2 * (l.map wt).sum - 2 * cost [ne] os := by
  have hes : ∀ n ∈ [ne], Even n ∧ 2 ≤ n := by simpa using hne
  rcases os with _ | ⟨n, os'⟩
  · have hc : cost [ne] [] = 1 := cost_one (by simp)
    rw [hc]
    exact path_of_gp (gpData_one hne) (getLast?_GP_nil [ne] (zeros []) [] [])
      (by rw [wt_neg, wt_ones_append, wt_zeros]; norm_num)
  · by_cases hex : ne = 2 ∧ os' = []
    · obtain ⟨rfl, rfl⟩ := hex
      obtain ⟨t, ht, _, hw⟩ :=
        last_std [2] [n] (fun m hm => (hes m hm).1) hos ((reps [n]).map neg) []
      rw [cost_two_one]
      exact path_of_gp (gpData_std hes (by simp) hos) ht (by rw [hw (by simp)]; norm_num)
    · have hc : cost [ne] (n :: os') = 1 := cost_one (by simpa using hex)
      rw [hc]
      have hcase : 4 ≤ ne ∨ os' ≠ [] := by
        by_cases h2 : ne = 2
        · exact Or.inr (fun h => hex ⟨h2, h⟩)
        · obtain ⟨m, hm⟩ := hne.1
          exact Or.inl (by omega)
      exact path_of_gp
        (gpData_two hne (hos n (by simp)) (fun m hm => hos m (by simp [hm])) hcase)
        (getLast?_GP_nil [ne] (zeros (n :: os')) _ _)
        (by rw [wt_neg, wt_ones_append, wt_zeros]; norm_num)

/-! ### At least two even sides -/

theorem exists_path_many (es os : List ℕ) (hes : ∀ n ∈ es, Even n ∧ 2 ≤ n)
    (hos : ∀ n ∈ os, Odd n ∧ 3 ≤ n) (hk : 2 ≤ es.length) :
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, v ∈ verts (es ++ os)) ∧
      l.length = (verts (es ++ os)).length ∧
      plen l = 2 * (l.map wt).sum - 2 * cost es os := by
  have hne : es ≠ [] := by
    rintro rfl
    simp at hk
  have hG := gpData_std hes hne hos
  obtain ⟨t, ht, habs, _⟩ := last_std es os hG.heven hos ((reps os).map neg) []
  obtain ⟨T, hT⟩ := (Stage.zero hG ht habs).iterate (es.length - 1) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := hT.final hG.heven (by omega) (by omega)
  exact ⟨T, h1, h2, h3, by rw [h4, cost_many os hk]⟩

/-! ### The general statement -/

/-- **Existence of optimal paths.**  For every box with even sides `es` and odd sides `os` there
is a Hamiltonian path of doubled length `2 ∑ wt - 2 * cost es os`. -/
theorem exists_path (es os : List ℕ) (hes : ∀ n ∈ es, Even n ∧ 2 ≤ n)
    (hos : ∀ n ∈ os, Odd n ∧ 3 ≤ n) (hne : es ++ os ≠ []) :
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, v ∈ verts (es ++ os)) ∧
      l.length = (verts (es ++ os)).length ∧
      plen l = 2 * (l.map wt).sum - 2 * cost es os := by
  rcases es with _ | ⟨n1, _ | ⟨n2, es'⟩⟩
  · obtain ⟨l, h1, h2, h3, h4⟩ := exists_path_odd os hos (by simpa using hne)
    exact ⟨l, h1, h2, h3, by rw [h4, cost_nil]; ring⟩
  · exact exists_path_one n1 os (hes n1 (by simp)) hos
  · exact exists_path_many _ os hes hos (by simp only [List.length_cons]; omega)

end GridHP.LM

#print axioms GridHP.LM.exists_path
