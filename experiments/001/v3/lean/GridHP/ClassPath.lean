import GridHP.Pairs

/-!
# The class path over the even fibres

`GP es c L1 L2 Rc` visits a whole antipodal class of orthants: all vertices whose coordinates on
the even sides `es` are all positive or all negative.  It starts at the innermost vertex
`ones es ++ c` of the positive orthant and alternates between the two orthants.
-/

namespace GridHP.LM

theorem prod_even : ∀ {es : List ℕ}, (∀ n ∈ es, Even n) → es.prod = 2 ^ es.length * halfProd es
  | [], _ => by simp
  | n :: es, h => by
      obtain ⟨m, hm⟩ := h n (by simp)
      have h2 : n / 2 = m := by omega
      rw [List.prod_cons, prod_even (fun m hm => h m (by simp [hm])), halfProd_cons,
        List.length_cons, pow_succ, h2, hm]
      ring

theorem wt_ones_append : ∀ (es : List ℕ) (z : V), wt (ones es ++ z) = (es.length : ℤ) + wt z
  | [], z => by simp
  | n :: es, z => by
      rw [ones_cons, List.cons_append, wt_cons, wt_ones_append es z, List.length_cons, abs_one]
      push_cast
      ring

theorem cj_ones_append : ∀ (es : List ℕ) (z : V) (i : ℕ), i < es.length →
    cj i (ones es ++ z) = 1
  | [], _, _, h => by simp at h
  | n :: es, z, 0, _ => by simp
  | n :: es, z, i + 1, h => by
      simpa using cj_ones_append es z i (by simpa using h)

theorem RepChain.full {os : List ℕ} {R : List V} (hR : RepChain os R) :
    (zeros os :: (R ++ R.map neg)).Nodup ∧ (∀ z ∈ R ++ R.map neg, z ∈ verts os) ∧
      (R ++ R.map neg).length + 1 = (verts os).length := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hR.nodup, hR.nodup.map neg_injective, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact not_posv_zeros os (hR.allpos _ h)
      · have := hR.allpos _ (mem_map_neg.mp h)
        rw [neg_zeros] at this
        exact not_posv_zeros os this
    · intro a ha b hb hab
      subst hab
      exact posv_neg (hR.allpos a ha) (hR.allpos _ (mem_map_neg.mp hb))
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hR.mem z h
    · have := neg_mem_verts (hR.mem _ (mem_map_neg.mp h))
      rwa [neg_neg] at this
  · have := hR.card
    simp only [List.length_append, List.length_map]
    omega

theorem getLast?_fibE_mem (es : List ℕ) (he : ∀ n ∈ es, Even n) {zs : List V} {a : V}
    (ha : a ∈ (fibE es zs).getLast?) : ∃ a0 ∈ zs.getLast?, a ∈ fibE es [a0] := by
  rcases List.eq_nil_or_concat zs with rfl | ⟨ys, r, rfl⟩
  · simp at ha
  · rw [List.concat_eq_append] at ha ⊢
    have h1 : (ys ++ [r]).getLast? = some r := by simp
    rw [getLast?_fibE_of es he h1] at ha
    have h2 : ones es ++ r = a := Option.some.inj (Option.mem_def.mp ha)
    refine ⟨r, by simp, ?_⟩
    rw [← h2]
    exact List.mem_of_mem_getLast? (Option.mem_def.mpr (getLast?_fibE es he r))

theorem head?_fibE_mem (es : List ℕ) (he : ∀ n ∈ es, Even n) {zs : List V} {b : V}
    (hb : b ∈ (fibE es zs).head?) : ∃ b0 ∈ zs.head?, b ∈ fibE es [b0] := by
  cases zs with
  | nil => simp at hb
  | cons b0 zs' =>
      have hne : fibE es [b0] ≠ [] := by
        intro h0
        have := getLast?_fibE es he b0
        rw [h0] at this
        simp at this
      have e : fibE es (b0 :: zs') = fibE es [b0] ++ fibE es zs' := fibE_append es [b0] zs'
      rw [e, List.head?_append_of_ne_nil _ hne] at hb
      exact ⟨b0, by simp, List.mem_of_mem_head? hb⟩

/-- the class path -/
def GP (es : List ℕ) (c : V) (L1 L2 Rc : List V) : List V :=
  GPg (ones es ++ c) (fibE es L1) (fibE es [c]).dropLast (fibE es L2) (fibE es Rc)

theorem head?_GP (es : List ℕ) (c : V) (L1 L2 Rc : List V) :
    (GP es c L1 L2 Rc).head? = some (ones es ++ c) := rfl

theorem getLast?_GP_nil (es : List ℕ) (c : V) (L1 L2 : List V) :
    (GP es c L1 L2 []).getLast? = some (neg (ones es ++ c)) := by
  unfold GP
  rw [GPg_getLast?]
  simp

theorem getLast?_GP_of (es : List ℕ) (he : ∀ n ∈ es, Even n) (c : V) (L1 L2 : List V)
    {Rc : List V} {r : V} (hr : Rc.getLast? = some r) :
    (GP es c L1 L2 Rc).getLast? = some (neg (ones es ++ r)) := by
  unfold GP
  rw [GPg_getLast?, getLast?_fibE_of es he hr]
  simp

/-- hypotheses under which `GP es (zeros os) L1 L2 Rc` is a loss-free path through a whole
antipodal class of orthants -/
structure GPData (es os : List ℕ) (L1 L2 Rc : List V) : Prop where
  hes : ∀ n ∈ es, Even n ∧ 2 ≤ n
  hos : ∀ n ∈ os, Odd n
  hne : es ≠ []
  c1 : L1.IsChain wa
  c2 : L2.IsChain wa
  c3 : Rc.IsChain wa
  mem : ∀ z ∈ L1 ++ L2 ++ Rc, z ∈ verts os
  nodup : (zeros os :: (L1 ++ L2 ++ Rc)).Nodup
  card : (L1 ++ L2 ++ Rc).length + 1 = (verts os).length
  junc : (fibE es [zeros os]).dropLast = [] → ∀ a ∈ L1.getLast?, ∀ b ∈ L2.head?, wa a b

namespace GPData

variable {es os : List ℕ} {L1 L2 Rc : List V}

theorem he2 (h : GPData es os L1 L2 Rc) : ∀ n ∈ es, 2 ≤ n := fun n hn => (h.hes n hn).2

theorem heven (h : GPData es os L1 L2 Rc) : ∀ n ∈ es, Even n := fun n hn => (h.hes n hn).1

theorem cA_mem (h : GPData es os L1 L2 Rc) : ones es ++ zeros os ∈ fibE es [zeros os] :=
  List.mem_of_mem_getLast? (Option.mem_def.mpr (getLast?_fibE es h.heven _))

theorem split (h : GPData es os L1 L2 Rc) :
    (fibE es [zeros os]).dropLast ++ [ones es ++ zeros os] = fibE es [zeros os] :=
  List.dropLast_append_getLast? _ (Option.mem_def.mpr (getLast?_fibE es h.heven _))

/-- the vertices of the positive orthant, in the order used by `GP`, are a rearrangement of the
fibres over all vertices of the odd box -/
theorem perm_all (h : GPData es os L1 L2 Rc) :
    ((ones es ++ zeros os) ::
        (fibE es L1 ++ (fibE es [zeros os]).dropLast ++ fibE es L2 ++ fibE es Rc)).Perm
      (fibE es (L1 ++ zeros os :: (L2 ++ Rc))) := by
  have e1 : L1 ++ zeros os :: (L2 ++ Rc) = L1 ++ ([zeros os] ++ (L2 ++ Rc)) := rfl
  have e : fibE es (L1 ++ zeros os :: (L2 ++ Rc)) =
      (fibE es L1 ++ (fibE es [zeros os]).dropLast) ++ (ones es ++ zeros os) ::
        (fibE es L2 ++ fibE es Rc) := by
    rw [e1, fibE_append, fibE_append, fibE_append, ← h.split]
    simp [List.append_assoc]
  rw [e]
  have := (List.perm_middle (a := ones es ++ zeros os)
    (l₁ := fibE es L1 ++ (fibE es [zeros os]).dropLast) (l₂ := fibE es L2 ++ fibE es Rc)).symm
  simpa [List.append_assoc] using this

theorem nodup_base (h : GPData es os L1 L2 Rc) : (L1 ++ zeros os :: (L2 ++ Rc)).Nodup := by
  have p : (L1 ++ zeros os :: (L2 ++ Rc)).Perm (zeros os :: (L1 ++ L2 ++ Rc)) := by
    simp [List.append_assoc]
  exact p.nodup_iff.mpr h.nodup

theorem mem_base (h : GPData es os L1 L2 Rc) :
    ∀ z ∈ L1 ++ zeros os :: (L2 ++ Rc), z ∈ verts os := by
  intro z hz
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with hz | rfl | hz | hz
  · exact h.mem z (by simp [hz])
  · exact zeros_mem_verts h.hos
  · exact h.mem z (by simp [hz])
  · exact h.mem z (by simp [hz])

theorem pos_base (h : GPData es os L1 L2 Rc) :
    ∀ z ∈ fibE es (L1 ++ zeros os :: (L2 ++ Rc)), ∀ i < es.length, 0 < cj i z :=
  fun z hz i hi => cj_pos_of_mem_fibE es h.he2 z hz i hi

theorem perm_GP (h : GPData es os L1 L2 Rc) :
    (fibE es (L1 ++ zeros os :: (L2 ++ Rc)) ++
      (fibE es (L1 ++ zeros os :: (L2 ++ Rc))).map neg).Perm (GP es (zeros os) L1 L2 Rc) := by
  have hp := h.perm_all
  have hk : 0 < es.length := List.length_pos_iff.mpr h.hne
  have hnd := hp.nodup_iff.mpr (nodup_fibE es h.nodup_base)
  exact ((hp.append (hp.map neg)).symm).trans
    (GPg_perm hnd (fun z hz => h.pos_base z (hp.mem_iff.mp hz) 0 hk))

theorem nodup_GP (h : GPData es os L1 L2 Rc) : (GP es (zeros os) L1 L2 Rc).Nodup :=
  h.perm_GP.nodup_iff.mp (nodup_append_neg (nodup_fibE es h.nodup_base)
    (fun z hz => h.pos_base z hz 0 (List.length_pos_iff.mpr h.hne)))

theorem mem_GP (h : GPData es os L1 L2 Rc) :
    ∀ w ∈ GP es (zeros os) L1 L2 Rc, w ∈ verts (es ++ os) := by
  intro w hw
  rcases List.mem_append.mp (h.perm_GP.mem_iff.mpr hw) with hw | hw
  · exact fibE_mem_verts es h.he2 h.mem_base w hw
  · have := neg_mem_verts (fibE_mem_verts es h.he2 h.mem_base _ (mem_map_neg.mp hw))
    rwa [neg_neg] at this

theorem length_GP (h : GPData es os L1 L2 Rc) :
    (GP es (zeros os) L1 L2 Rc).length = 2 * (halfProd es * (verts os).length) := by
  rw [← h.perm_GP.length_eq, List.length_append, List.length_map, length_fibE es _ h.he2]
  have := h.card
  simp only [List.length_append, List.length_cons] at this ⊢
  rw [← this]
  ring

theorem sign_GP (h : GPData es os L1 L2 Rc) :
    ∀ w ∈ GP es (zeros os) L1 L2 Rc, ∀ i < es.length, 0 < cj i w * cj (es.length - 1) w := by
  intro w hw i hi
  have hk : es.length - 1 < es.length := by omega
  rcases List.mem_append.mp (h.perm_GP.mem_iff.mpr hw) with hw | hw
  · exact mul_pos (h.pos_base w hw i hi) (h.pos_base w hw _ hk)
  · have h1 := h.pos_base _ (mem_map_neg.mp hw) i hi
    have h2 := h.pos_base _ (mem_map_neg.mp hw) _ hk
    rw [cj_neg] at h1 h2
    have := mul_pos h1 h2
    rwa [neg_mul_neg] at this

theorem wa_centre (h : GPData es os L1 L2 Rc) :
    ∀ d ∈ fibE es [zeros os], ∀ w ∈ fibE es (L1 ++ zeros os :: (L2 ++ Rc)), wa d w := by
  intro d hd w hw
  obtain ⟨z0, hz0, hw'⟩ := mem_fibE_singleton es hw
  exact wa_fibE es h.he2 (wa_zeros_left (length_of_mem_verts (h.mem_base z0 hz0))) d hd w hw'

theorem isChain_GP (h : GPData es os L1 L2 Rc) : (GP es (zeros os) L1 L2 Rc).IsChain lf := by
  have hsub : ∀ z ∈ fibE es L1 ++ (fibE es [zeros os]).dropLast ++ fibE es L2 ++ fibE es Rc,
      z ∈ fibE es (L1 ++ zeros os :: (L2 ++ Rc)) := fun z hz =>
    h.perm_all.mem_iff.mp (List.mem_cons_of_mem _ hz)
  unfold GP
  refine GPg_isChain (isChain_fibE es h.he2 h.c1) ?_ (isChain_fibE es h.he2 h.c2)
    (isChain_fibE es h.he2 h.c3) ?_ ?_
  · intro d hd z hz
    exact h.wa_centre d (List.mem_of_mem_dropLast hd) z (hsub z (List.mem_append_left _ hz))
  · intro z hz
    exact h.wa_centre _ h.cA_mem z (hsub z hz)
  · intro hD a ha b hb
    obtain ⟨a0, ha0, ha'⟩ := getLast?_fibE_mem es h.heven ha
    obtain ⟨b0, hb0, hb'⟩ := head?_fibE_mem es h.heven hb
    exact wa_fibE es h.he2 (h.junc hD a0 ha0 b0 hb0) a ha' b hb'

/-- the doubled length of the class path -/
theorem plen_GP (h : GPData es os L1 L2 Rc) {t : V}
    (ht : (GP es (zeros os) L1 L2 Rc).getLast? = some t) :
    plen (GP es (zeros os) L1 L2 Rc) =
      2 * ((GP es (zeros os) L1 L2 Rc).map wt).sum - (es.length : ℤ) - wt t := by
  rw [plen_of_chain _ h.isChain_GP (ones es ++ zeros os) (Option.mem_def.mpr (head?_GP ..)) t
    (Option.mem_def.mpr ht), wt_ones_append, wt_zeros]
  ring

end GPData

end GridHP.LM
