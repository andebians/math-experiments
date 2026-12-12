import Recovery

/- Rectangle lemma and S-primality for the sparse wedge.
   The coordinate types are arbitrary, with no decidable equality needed. -/
namespace Bridge

variable {X Y : Type}

def Separate {V : Type} (f : V → X) (g : V → Y) : Prop :=
  ∀ i j, f i = f j → g i = g j → i = j

def top (xs : List Int) := flip xs (empty xs)

def Side (xs : List Int) (f : Mask xs → X) (g : Mask xs → Y) : Prop :=
  (∃ i, f i = f (empty xs) ∧ g i = g (top xs)) ∧
  (f (empty xs) = f (top xs) → ∀ i, f i = f (empty xs))

/-- Two disjoint layers, with switches only at the ends. -/
theorem layers (xs : List Int) (f : Bool → Mask xs → X) (g : Bool → Mask xs → Y)
    (apart : ∀ i j, f false i = f true j → g false i = g true j → False)
    (start : f false (empty xs) = f true (empty xs) ∨ g false (empty xs) = g true (empty xs))
    (finish : f false (top xs) = f true (top xs) ∨ g false (top xs) = g true (top xs))
    (s : ∀ b, Side xs (f b) (g b)) (t : ∀ b, Side xs (g b) (f b)) :
    (∃ b i, f b i = f false (empty xs) ∧ g b i = g true (top xs)) ∧
    (f false (empty xs) = f true (top xs) → ∀ b i, f b i = f false (empty xs)) := by
  obtain ⟨i,ix,iy⟩ := (s false).1
  obtain ⟨j,jx,jy⟩ := (s true).1
  obtain ⟨k,ky,kx⟩ := (t false).1
  obtain ⟨l,ly,lx⟩ := (t true).1
  constructor
  · rcases start with a | a
    · exact ⟨true,j,jx.trans a.symm,jy⟩
    rcases finish with z | z
    · exact False.elim (apart k l (kx.trans (z.trans lx.symm)) (ky.trans (a.trans ly.symm)))
    · exact ⟨false,i,ix,iy.trans z⟩
  · intro h b v
    have a := start.resolve_right (fun e =>
      apart (empty xs) l (h.trans lx.symm) (e.trans ly.symm))
    have z := finish.resolve_right (fun e =>
      apart i (top xs) (ix.trans h) (iy.trans e))
    cases b
    · exact (s false).2 (h.trans z.symm) v
    · exact ((s true).2 (a.symm.trans h) v).trans a.symm

theorem corner_lemma (xs : List Int) (f : Mask xs → X) (g : Mask xs → Y)
    (inj : Separate f g)
    (grid : ∀ i j, CornerStep xs i j → f i = f j ∨ g i = g j) :
    Side xs f g ∧ Side xs g f := by
  induction xs with
  | nil => exact ⟨⟨⟨(),rfl,rfl⟩,fun _ _ => rfl⟩,⟨⟨(),rfl,rfl⟩,fun _ _ => rfl⟩⟩
  | cons x xs ih =>
    let F := fun (b : Bool) (i : Mask xs) => f (b,i)
    let G := fun (b : Bool) (i : Mask xs) => g (b,i)
    have sub (b : Bool) : Side xs (F b) (G b) ∧ Side xs (G b) (F b) :=
      ih (F b) (G b)
        (fun i j e d => congrArg (@Prod.snd Bool (Mask xs)) (inj (b,i) (b,j) e d))
        (fun i j h => grid (b,i) (b,j) (Or.inr ⟨rfl,h⟩))
    have apart (i j : Mask xs) (e : F false i = F true j) (d : G false i = G true j) : False := by
      have bad : false = true :=
        congrArg (@Prod.fst Bool (Mask xs)) (inj (false,i) (true,j) e d)
      contradiction
    have a := grid (false,empty xs) (true,empty xs) (Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩)
    have z := grid (false,top xs) (true,top xs) (Or.inl ⟨rfl,rfl,rfl,Or.inr rfl⟩)
    obtain ⟨⟨b,i,h⟩,lin⟩ := layers xs F G apart a z (fun b => (sub b).1) (fun b => (sub b).2)
    obtain ⟨⟨c,j,k⟩,lin'⟩ := layers xs G F (fun i j e d => apart i j d e)
      a.symm z.symm (fun b => (sub b).2) (fun b => (sub b).1)
    exact ⟨⟨⟨(b,i),h⟩,fun e v => lin e v.1 v.2⟩,⟨⟨(c,j),k⟩,fun e v => lin' e v.1 v.2⟩⟩

def armA (a b : List Int) (i : Mask a) : Vertex a b :=
  ⟨(i,empty b),Or.inr rfl⟩

def armB (a b : List Int) (j : Mask b) : Vertex a b :=
  ⟨(empty a,j),Or.inl rfl⟩

theorem same_line {a b : List Int} (f : Vertex a b → X) (g : Vertex a b → Y)
    (inj : Separate f g)
    (grid : ∀ p q, Sparse p q → f p = f q ∨ g p = g q)
    (line : f (left a b) = f (right a b)) :
    ∀ p, f p = f (armA a b (empty a)) := by
  have A := corner_lemma a (f ∘ armA a b) (g ∘ armA a b)
    (fun i j e d => congrArg (fun v : Vertex a b => v.val.1)
      (inj (armA a b i) (armA a b j) e d))
    (fun i j h => grid (armA a b i) (armA a b j) (Or.inl ⟨rfl,h⟩))
  have B := corner_lemma b (f ∘ armB a b) (g ∘ armB a b)
    (fun i j e d => congrArg (fun v : Vertex a b => v.val.2)
      (inj (armB a b i) (armB a b j) e d))
    (fun i j h => grid (armB a b i) (armB a b j) (Or.inr (Or.inl ⟨rfl,h⟩)))
  obtain ⟨i,iy,ix⟩ := A.2.1
  obtain ⟨j,jy,jx⟩ := B.2.1
  have eq := inj (armA a b i) (armB a b j) (ix.trans (line.trans jx.symm))
    (iy.trans jy.symm)
  have ei : i = empty a := congrArg (fun v : Vertex a b => v.val.1) eq
  have ej : empty b = j := congrArg (fun v : Vertex a b => v.val.2) eq
  subst i
  subst j
  intro p
  rcases p.property with h | h
  · have e : p = armB a b p.val.2 := Subtype.ext (Prod.ext h rfl)
    rw [e]
    exact B.1.2 jx _
  · have e : p = armA a b p.val.1 := Subtype.ext (Prod.ext rfl h)
    rw [e]
    exact A.1.2 ix _

/-- Every injective rook placement is contained in a single grid line. -/
theorem sparse_prime (a b : List Int) (f : Vertex a b → X) (g : Vertex a b → Y)
    (inj : Separate f g)
    (grid : ∀ p q, Sparse p q → f p = f q ∨ g p = g q) :
    (∀ p q, f p = f q) ∨ (∀ p q, g p = g q) := by
  rcases grid (left a b) (right a b) (Or.inr (Or.inr ⟨rfl,rfl⟩)) with h | h
  · have e := same_line f g inj grid h
    exact Or.inl (fun p q => (e p).trans (e q).symm)
  · have e := same_line g f (fun i j a b => inj i j b a)
      (fun p q e => (grid p q e).symm) h
    exact Or.inr (fun p q => (e p).trans (e q).symm)

#print axioms corner_lemma
#print axioms sparse_prime
end Bridge
