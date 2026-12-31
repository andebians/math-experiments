import Series
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}
variable {R : Orders D} {S : Finset K}

def Series.sys (B : Series R S) : System D :=
  ⟨R.Pt,R.place,B.t,B.s,B.d,B.pos,R.budget B.t B.nt B.s B.outside B.d B.deg⟩

lemma Series.ok (B : Series R S) (p : R.Pt) {f : K} (m : f ∈ S) :
    (R.place p).V (B.t p*f) (2*B.n p f) := by
  intro _
  rw [B.value p f m]
  push_cast
  exact le_rfl

lemma Series.posV (B : Series R S) (p : R.Pt) {f : K} (m : f ∈ S) (h : B.n p f ≠ 0) :
    (R.place p).V (B.t p*f) 1 := (R.place p).mono (B.ok p m) (by omega)

lemma Series.noBase (B : Series R S) (p : R.Pt)
    (h : ∀ f ∈ S, (R.place p).V (B.t p*f) 1) : False := by
  obtain ⟨f,hf,e⟩ := B.base p
  have q := h f hf
  rw [e] at q
  have k := q one_ne_zero
  simp [R.const D.map_one_eq_zero one_ne_zero] at k

lemma unscale (P : Place D) {a f : K} {i : ℕ} (da : D a = 0) (na : a ≠ 0)
    (h : P.V (a*f) i) : P.V f i := by
  simpa only [inv_mul_cancel_left₀ na] using scale P (a := a⁻¹)
    (by simp [Derivation.leibniz_inv,da]) h

lemma plusV (P : Place D) {f g : K} {i : ℕ} (h : P.V f i) (k : P.V g i) :
    P.V (f+g) i := by
  have u := scale P (a := -1) (by simp) k
  simpa using P.sub h u

lemma sqScaled {f r : K} (e : r^2 = f) : Scaled D f :=
  ⟨1,r,by simp,one_ne_zero,by rw [one_mul,e]⟩

lemma oneScaled : Scaled D (1:K) := sqScaled (r := 1) (by simp)
end Geometry017.Direct
