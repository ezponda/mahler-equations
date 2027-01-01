import ArticleOne.I4ContactoAxis
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι Y : Type} [Fintype ι]

def upperClearing (p a b : ℕ) (y : Y → Series) (f : ι → Series) :=
  ∃ c : ℕ, ∀ A : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ g : Rot p,
    IsPrimitiveRoot (rootVal p g) (p^(n*a)) →
    ∃ (D E : Series) (s : ℕ), A*s ≤ b^n ∧ clearsAt g y s D ∧ clearsAt g f (c*b^n) E

lemma scaledDegree {b c J n : ℕ} (p : 0 < b) (h : J ≤ n) (l : 2*b^J < c) :
    2*(b^n / c) < b^(n-J) := by
  by_contra! e
  have t := Nat.mul_lt_mul_of_pos_right l (pow_pos p (n-J))
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le h] at t
  have v := Nat.mul_le_mul_left c e
  rw [mul_left_comm] at v
  have := Nat.mul_div_le (b^n) c
  omega
theorem sampleFromUpper (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N)
    (y : Y → Series) (upper : upperClearing x.val (u x) (index S u) y f) :
    slopeSample x.val y f := by
  obtain ⟨J,t⟩ := allPositive hs x u r slope wu px U N f z eq cone fast
  obtain ⟨c,bound⟩ := upper
  let b := index S u
  have two : 2 ≤ b := by
    have le : x.val ≤ x.val^(u x) := Nat.le_self_pow px.ne' _
    unfold b
    rw [(offAxis hs x u).1]
    exact (hs _ x.property).two_le.trans (le.trans (Nat.le_mul_of_pos_right _ (indexPos hs _)))
  let C := c+2*b^J+1
  refine ⟨b,C,two,by unfold C; omega,?_⟩
  intro A
  obtain ⟨M,h⟩ := bound A
  refine ⟨max M J,?_⟩
  intro n hn
  obtain ⟨m,j⟩ := max_le_iff.mp hn
  obtain ⟨g,prim⟩ := primitiveLevel (hs _ x.property) (n*u x)
  obtain ⟨D,E,s,w,slow,quick⟩ := h n m g prim
  refine ⟨g,D,E,s,w,slow,clearsRaise quick (Nat.mul_le_mul_right _ (show c ≤ C by unfold C; omega)),?_⟩
  apply t _ (Nat.mul_le_mul_right _ j) g prim
  rw [Nat.mul_div_cancel _ px]
  exact scaledDegree (indexPos hs u) j (by unfold C b; omega)
