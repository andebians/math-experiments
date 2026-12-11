import GridHP.RepChain

/-!
# Further facts on `reps`, fibres over the even sides, and antipodal pairs
-/

namespace GridHP.LM

/-! ### `reps` and `reps'` -/

theorem lo_zeros_mem_reps (n : ℕ) (os : List ℕ) : (lo n :: zeros os) ∈ reps (n :: os) := by
  show (lo n :: zeros os) ∈ stepR n (zeros os) (reps os) (reps os)
  unfold stepR
  exact List.mem_append_left _ (mem_fib.mpr ⟨zeros os, by simp, lo n, by simp [pos], rfl⟩)

theorem reps_ne_nil (n : ℕ) (os : List ℕ) : reps (n :: os) ≠ [] :=
  List.ne_nil_of_mem (lo_zeros_mem_reps n os)

theorem wt_last_reps : ∀ {os : List ℕ}, (∀ n ∈ os, Odd n ∧ 3 ≤ n) →
    ∀ b ∈ (reps os).getLast?, wt b = 2
  | [], _, b, hb => by simp [reps] at hb
  | n :: os, h, b, hb => by
      have h' : ∀ m ∈ os, Odd m ∧ 3 ≤ m := fun m hm => h m (by simp [hm])
      have ih := wt_last_reps h'
      change b ∈ (stepR n (zeros os) (reps os) (reps os)).getLast? at hb
      unfold stepR at hb
      rcases hQ : reps os with _ | ⟨q, Q⟩
      · rw [hQ] at hb
        simp [fib_singleton, getLast?_pos] at hb
        subst hb
        simp [lo_odd (h n (by simp)).1]
      · have hne : (reps os).map (fun v => (0 : ℤ) :: v) ≠ [] := by simp [hQ]
        rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_map] at hb
        simp at hb
        obtain ⟨b', hb', rfl⟩ := hb
        simp [ih b' hb']

theorem reps'_junction {n : ℕ} {os : List ℕ} (hne : reps os ≠ []) :
    ∀ a ∈ (reps' n os).getLast?, ∀ b ∈ ((reps' n os).map neg).head?, wa a b := by
  obtain ⟨q, Q, hQ⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨x0, xs, hx⟩ := List.exists_cons_of_ne_nil (pos_ne_nil n)
  intro a ha b hb
  unfold reps' stepR at ha hb
  rw [hQ] at ha hb
  rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_map, List.getLast?_reverse] at ha
  simp at ha; subst ha
  rw [hx] at hb
  simp [fib_cons] at hb
  subst hb
  simp [wa_refl]

/-! ### Coordinates -/

/-- `i`-th coordinate (`0` if out of range) -/
def cj : ℕ → V → ℤ
  | _, [] => 0
  | 0, x :: _ => x
  | i + 1, _ :: v => cj i v

@[simp] theorem cj_nil (i : ℕ) : cj i [] = 0 := by cases i <;> rfl
@[simp] theorem cj_zero_cons (x : ℤ) (v : V) : cj 0 (x :: v) = x := rfl
@[simp] theorem cj_succ_cons (i : ℕ) (x : ℤ) (v : V) : cj (i + 1) (x :: v) = cj i v := rfl

theorem cj_neg : ∀ (i : ℕ) (v : V), cj i (neg v) = - cj i v
  | _, [] => by simp
  | 0, x :: v => by simp
  | i + 1, x :: v => by simp [cj_neg i v]

/-! ### Fibres over the even sides -/

/-- fibres over all even sides: each new coordinate runs through the positive half of its side -/
def fibE : List ℕ → List V → List V
  | [], zs => zs
  | n :: es, zs => fib (pos n) (fibE es zs)

/-- innermost magnitudes of the even sides -/
def ones (es : List ℕ) : V := es.map (fun _ => 1)

/-- product of the half side lengths -/
def halfProd (es : List ℕ) : ℕ := (es.map (· / 2)).prod

@[simp] theorem fibE_nil (zs : List V) : fibE [] zs = zs := rfl
theorem fibE_cons (n : ℕ) (es : List ℕ) (zs : List V) :
    fibE (n :: es) zs = fib (pos n) (fibE es zs) := rfl
@[simp] theorem ones_nil : ones [] = [] := rfl
@[simp] theorem ones_cons (n : ℕ) (es : List ℕ) : ones (n :: es) = 1 :: ones es := rfl
@[simp] theorem halfProd_nil : halfProd [] = 1 := rfl
@[simp] theorem halfProd_cons (n : ℕ) (es : List ℕ) :
    halfProd (n :: es) = n / 2 * halfProd es := by simp [halfProd]

@[simp] theorem fibE_nil_right : ∀ es : List ℕ, fibE es [] = []
  | [] => rfl
  | n :: es => by simp [fibE_cons, fibE_nil_right es]

theorem fibE_append : ∀ (es : List ℕ) (z₁ z₂ : List V),
    fibE es (z₁ ++ z₂) = fibE es z₁ ++ fibE es z₂
  | [], _, _ => rfl
  | n :: es, z₁, z₂ => by simp [fibE_cons, fibE_append es, fib_append]

theorem length_fibE : ∀ (es : List ℕ) (zs : List V), (∀ n ∈ es, 2 ≤ n) →
    (fibE es zs).length = zs.length * halfProd es
  | [], zs, _ => by simp
  | n :: es, zs, h => by
      rw [fibE_cons, length_fib, length_fibE es zs (fun m hm => h m (by simp [hm])),
        length_pos (h n (by simp)), halfProd_cons]
      ring

theorem nodup_fibE : ∀ (es : List ℕ) {zs : List V}, zs.Nodup → (fibE es zs).Nodup
  | [], _, h => h
  | n :: es, _, h => nodup_fib (nodup_pos n) (nodup_fibE es h)

theorem isChain_fibE : ∀ (es : List ℕ) {zs : List V}, (∀ n ∈ es, 2 ≤ n) → zs.IsChain wa →
    (fibE es zs).IsChain wa
  | [], _, _, h => h
  | n :: es, _, he, h =>
      isChain_fib (pos_all_nonneg (he n (by simp)))
        (isChain_fibE es (fun m hm => he m (by simp [hm])) h)

theorem fibE_mem_verts : ∀ (es : List ℕ) {zs : List V} {os : List ℕ}, (∀ n ∈ es, 2 ≤ n) →
    (∀ z ∈ zs, z ∈ verts os) → ∀ w ∈ fibE es zs, w ∈ verts (es ++ os)
  | [], _, _, _, h, w, hw => h w hw
  | n :: es, zs, os, he, h, w, hw => by
      obtain ⟨z, hz, x, hx, rfl⟩ := mem_fib.mp hw
      show x :: z ∈ verts (n :: (es ++ os))
      exact mem_verts_cons.mpr ⟨x, pos_mem_coords (he n (by simp)) hx, z,
        fibE_mem_verts es (fun m hm => he m (by simp [hm])) h z hz, rfl⟩

theorem cj_pos_of_mem_fibE : ∀ (es : List ℕ) {zs : List V}, (∀ n ∈ es, 2 ≤ n) →
    ∀ w ∈ fibE es zs, ∀ i < es.length, 0 < cj i w
  | [], _, _, _, _, i, hi => by simp at hi
  | n :: es, zs, he, w, hw, i, hi => by
      obtain ⟨z, hz, x, hx, rfl⟩ := mem_fib.mp hw
      cases i with
      | zero => exact pos_pos (he n (by simp)) hx
      | succ i =>
          exact cj_pos_of_mem_fibE es (fun m hm => he m (by simp [hm])) z hz i (by simpa using hi)

/-- vertices in fibres over weakly agreeing base vertices weakly agree -/
theorem wa_fibE : ∀ (es : List ℕ) {a b : V}, (∀ n ∈ es, 2 ≤ n) → wa a b →
    ∀ z ∈ fibE es [a], ∀ w ∈ fibE es [b], wa z w
  | [], a, b, _, hab, z, hz, w, hw => by
      simp at hz hw; subst hz; subst hw; exact hab
  | n :: es, a, b, he, hab, z, hz, w, hw => by
      obtain ⟨z', hz', x, hx, rfl⟩ := mem_fib.mp hz
      obtain ⟨w', hw', y, hy, rfl⟩ := mem_fib.mp hw
      exact (wa_cons _ _ _ _).mpr
        ⟨(mul_pos (pos_pos (he n (by simp)) hx) (pos_pos (he n (by simp)) hy)).le,
          wa_fibE es (fun m hm => he m (by simp [hm])) hab z' hz' w' hw'⟩

theorem mem_fibE_singleton : ∀ (es : List ℕ) {zs : List V} {w : V}, w ∈ fibE es zs →
    ∃ z ∈ zs, w ∈ fibE es [z]
  | [], zs, w, h => ⟨w, h, by simp⟩
  | n :: es, zs, w, h => by
      obtain ⟨z, hz, x, hx, rfl⟩ := mem_fib.mp h
      obtain ⟨z0, hz0, hz1⟩ := mem_fibE_singleton es hz
      exact ⟨z0, hz0, mem_fib.mpr ⟨z, hz1, x, hx, rfl⟩⟩

theorem getLast?_fibE : ∀ (es : List ℕ), (∀ n ∈ es, Even n) → ∀ z : V,
    (fibE es [z]).getLast? = some (ones es ++ z)
  | [], _, z => rfl
  | n :: es, he, z => by
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp
        (getLast?_fibE es (fun m hm => he m (by simp [hm])) z)
      rw [fibE_cons, hys, getLast?_fib_concat (pos_ne_nil n), getLast?_pos,
        lo_even (he n (by simp))]
      rfl

theorem getLast?_fibE_of (es : List ℕ) (he : ∀ n ∈ es, Even n) {zs : List V} {r : V}
    (h : zs.getLast? = some r) : (fibE es zs).getLast? = some (ones es ++ r) := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [fibE_append, List.getLast?_append, getLast?_fibE es he r]
  rfl

end GridHP.LM
