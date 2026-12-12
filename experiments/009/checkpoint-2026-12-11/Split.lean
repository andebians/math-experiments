import Bounds
namespace Bridge

abbrev Mark := Int × Bool
abbrev val : Mark → Int := Prod.fst
def red (x : Mark) := if x.2 then x.1 else 0
def negM (x : Mark) : Mark := (-x.1,x.2)
def dblM (x : Mark) : Mark := (2*x.1,x.2)
def mass (f : Mark → Int) (l : List Mark) := (l.map f).sum

theorem m_append (f : Mark → Int) (l r : List Mark) :
    mass f (l ++ r) = mass f l + mass f r := by simp [mass,sum_append]

theorem m_neg (l : List Mark) :
    mass val (l.map negM) = -mass val l ∧ mass red (l.map negM) = -mass red l := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    cases b <;> simp [mass,negM,val,red] at * <;> omega

theorem m_dbl (l : List Mark) :
    mass val (l.map dblM) = 2*mass val l ∧ mass red (l.map dblM) = 2*mass red l := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    cases b <;> simp [mass,dblM,val,red] at * <;> omega

structure Divide (l p q r : List Mark) : Prop where
  mem : ∀ x, x ∈ p ++ q ++ r → x ∈ l
  len : l.length = p.length + q.length + r.length
  total : ∀ f, mass f l = mass f p + mass f q + mass f r

theorem split_masks (l : List Mark) (s t : Mask (l.map val)) :
    ∃ p q r, Divide l p q r ∧
      weight (l.map val) s - weight (l.map val) t = mass val p - mass val q ∧
      (s ≠ t → 0 < p.length + q.length) := by
  induction l with
  | nil =>
    exact ⟨[],[],[],⟨by simp,rfl,by simp [mass]⟩,rfl,fun h => False.elim (h rfl)⟩
  | cons x l ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    obtain ⟨p,q,r,⟨mem,len,total⟩,diff,ne⟩ := ih s t
    have same (i : Bool) : ((i,s) : Bool × Mask (l.map val)) ≠ (i,t) → 0 < p.length + q.length :=
      fun h => ne (fun e => h (by rw [e]))
    simp only [List.mem_append] at mem
    have add (f : Mark → Int) (a : List Mark) : mass f (x::a) = f x + mass f a := by simp [mass]
    cases b <;> cases c
    · refine ⟨p,q,x::r,⟨?_,by simp; omega,?_⟩,?_,same false⟩
      · simp only [List.mem_append,List.mem_cons]; grind
      · intro f; rw [add,add,total]; omega
      · simp [weight]; omega
    · refine ⟨p,x::q,r,⟨?_,by simp; omega,?_⟩,?_,by simp; omega⟩
      · simp only [List.mem_append,List.mem_cons]; grind
      · intro f; rw [add,add,total]; omega
      · rw [add]; simp [weight]; omega
    · refine ⟨x::p,q,r,⟨?_,by simp; omega,?_⟩,?_,by simp; omega⟩
      · simp only [List.mem_append,List.mem_cons]; grind
      · intro f; rw [add,add,total]; omega
      · rw [add]; simp [weight]; omega
    · refine ⟨p,q,x::r,⟨?_,by simp; omega,?_⟩,?_,same true⟩
      · simp only [List.mem_append,List.mem_cons]; grind
      · intro f; rw [add,add,total]; omega
      · simp [weight]; omega

end Bridge

namespace Bridge
structure Gap (U : Units) (N : Nat) (l : List Mark) : Prop where
  ok : ∀ x ∈ l, U.ok x.1
  agree : ∀ x ∈ l, ∀ y ∈ l, Near N x.1 y.1 → x.2 = y.2

variable {U : Units} {N : Nat} {l : List Mark}

theorem Gap.sub (h : Gap U N l) {s : List Mark} (sub : ∀ x ∈ s, x ∈ l) :
    Gap U N s :=
  ⟨fun x hx => h.ok x (sub x hx),fun x hx y hy => h.agree x (sub x hx) y (sub y hy)⟩

theorem Gap.mono (h : Gap U N l) {B : Nat} (le : B ≤ N) : Gap U B l :=
  ⟨h.ok,fun x hx y hy e => h.agree x hx y hy (e.mono le)⟩

theorem Gap.transform (h : Gap U N l) {s : List Mark}
    (links : ∀ x ∈ s, U.ok x.1 ∧ ∃ y ∈ l, x.2 = y.2 ∧ Near 2 y.1 x.1) :
    Gap U (N/4) s := by
  refine ⟨fun x hx => (links x hx).1,?_⟩
  intro x hx y hy e
  obtain ⟨a,ha,ea,na⟩ := (links x hx).2
  obtain ⟨b,hb,eb,nb⟩ := (links y hy).2
  exact ea.trans ((h.agree a ha b hb (((na.trans e).trans nb.symm).mono (by omega))).trans eb.symm)

theorem reduce_gap (h : Gap U N l) {p q r : List Mark} (m : Divide l p q r)
    (eq : mass val p = mass val q) (pos : 0 < q.length)
    (more : 0 < r.length) (zero : mass val l = 0)
    (short : ∀ s : List Mark, s.length < l.length → Gap U (N/4) s →
      mass val s = 0 → mass red s = 0) : mass red l = 0 := by
  have len := m.len
  have tot := m.total val
  have tr := m.total red
  have mem := m.mem
  simp only [List.mem_append] at mem
  have a := short (p ++ q.map negM) (by simp; omega)
  have b := short (p.map dblM ++ r) (by simp; omega)
  have self (x : Mark) (hx : x ∈ l) :
      U.ok x.1 ∧ ∃ y ∈ l, x.2 = y.2 ∧ Near 2 y.1 x.1 :=
    ⟨h.ok x hx,x,hx,rfl,near_factor (Or.inl rfl)⟩
  have ga : Gap U (N/4) (p ++ q.map negM) := by
    apply h.transform
    intro x hx
    rcases List.mem_append.mp hx with hp | hq
    · exact self x (mem x (Or.inl (Or.inl hp)))
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    have yl := mem y (Or.inl (Or.inr hy))
    exact ⟨U.neg _ (h.ok y yl),y,yl,rfl,
      ((near_sign (x := -y.1) (Or.inr rfl)).symm).mono (by decide)⟩
  have gb : Gap U (N/4) (p.map dblM ++ r) := by
    apply h.transform
    intro x hx
    rcases List.mem_append.mp hx with hp | hr
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      have yl := mem y (Or.inl (Or.inl hy))
      exact ⟨U.dbl _ (h.ok y yl),y,yl,rfl,(near_factor (Or.inr rfl)).symm⟩
    exact self x (mem x (Or.inr hr))
  have na := m_neg q
  have nb := m_dbl p
  have ha := a ga (by rw [m_append]; omega)
  have hb := b gb (by rw [m_append]; omega)
  rw [m_append] at ha hb
  omega

def halfM (x : Mark) : Mark := (x.1/2,x.2)

theorem normalize_gap {l : List Mark} (h : Gap U N l) (zero : mass val l = 0) (bad : mass red l ≠ 0) :
    ∃ u : Mark, ∃ xs : List Mark, u.1 % 2 = 1 ∧ (u::xs).length = l.length ∧
      Gap U N (u::xs) ∧ mass val (u::xs) = 0 ∧ mass red (u::xs) ≠ 0 := by
  match l with
  | [] => exact False.elim (bad rfl)
  | x::t =>
    by_cases ho : ∃ u ∈ x::t, u.1 % 2 = 1
    · obtain ⟨u,hu,huo⟩ := ho
      obtain ⟨p,q,ep⟩ := List.mem_iff_append.mp hu
      have perm : (x::t).Perm (u :: (p ++ q)) := ep ▸ List.perm_middle
      have em (f : Mark → Int) : mass f (x::t) = mass f (u::(p++q)) := by
        rw [ep, m_append]
        change _ + (f u + mass f q) = f u + mass f (p ++ q)
        rw [m_append]; omega
      exact ⟨u,p++q,huo,perm.length_eq.symm,h.sub (fun _ => perm.mem_iff.mpr),
        (em val).symm.trans zero,fun e => bad ((em red).trans e)⟩
    · have back : ((x::t).map halfM).map dblM = x::t := by
        rw [List.map_map]
        refine Eq.trans (List.map_congr_left (g := id) ?_) ?_
        · intro a ha
          have he : a.1 % 2 ≠ 1 := fun e => ho ⟨a,ha,e⟩
          exact Prod.ext (show 2*(a.1/2) = a.1 by omega) rfl
        · simp
      have gh : Gap U N ((x::t).map halfM) := by
        rw [← back] at h
        have mem (a) (ha : a ∈ (x::t).map halfM) := List.mem_map_of_mem (f := dblM) ha
        exact ⟨fun a ha => U.half _ (h.ok _ (mem a ha)),
          fun a ha b hb e => h.agree (dblM a) (mem a ha) (dblM b) (mem b hb) (e.scale 2)⟩
      have mm := m_dbl ((x::t).map halfM)
      rw [back] at mm
      have nz := U.nz _ (h.ok x (by simp))
      have even : x.1 % 2 ≠ 1 := fun e => ho ⟨x,by simp,e⟩
      have lt : (halfM x).1.natAbs < x.1.natAbs := by unfold halfM; simp; omega
      obtain ⟨u,xs,o,le,g,z,b⟩ := normalize_gap gh (by omega) (by omega)
      exact ⟨u,xs,o,le.trans (List.length_map _),g,z,b⟩
termination_by (l.headD (0,false)).1.natAbs
decreasing_by simpa [List.headD] using lt

end Bridge
