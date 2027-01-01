import ArticleOne.BLatOutput
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {J : Type} {α : K} {L : Lattice α} {G H A B : ℕ}
abbrev ZPoly (J : Type) := MvPolynomial J (Polynomial K)

def Controlled (L : Lattice α) (H A : ℕ) (P : ZPoly J) :=
  (∀ s, (P.coeff s).natDegree ≤ H) ∧ ∀ s i, L.bounded A ((P.coeff s).coeff i)

def Acts (L : Lattice α) (G B : ℕ) (P : ZPoly J) :=
  ∀ ⦃H A : ℕ⦄ ⦃V : ZPoly J⦄, Controlled L H A V → Controlled L (G+H) (B*A) (P*V)

variable {P Q : ZPoly J}

theorem Acts.mono (h : Acts L G B P) {g b : ℕ} (hg : G ≤ g) (hb : B ≤ b) :
    Acts L g b P := by
  intro H A V hv
  exact ⟨fun s => ((h hv).1 s).trans (Nat.add_le_add_right hg _),
    fun s i => L.mono ((h hv).2 s i) (Nat.mul_le_mul_right _ hb)⟩

theorem Acts.mul (p : Acts L G B P) (q : Acts L H A Q) : Acts L (G+H) (B*A) (P*Q) := by
  intro h a V v
  rw [mul_assoc,add_assoc,mul_assoc]
  exact p (q v)

theorem Acts.one : Acts L 0 1 (1 : ZPoly J) := by
  intro h a V v; simpa using v

theorem Acts.pow (p : Acts L G B P) (n : ℕ) : Acts L (n*G) (B^n) (P^n) := by
  induction n with
  | zero => simpa using (Acts.one (L := L) (J := J))
  | succ n ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul p

theorem Acts.prod {ι : Type} (s : Finset ι) (f : ι → ZPoly J) (g b : ι → ℕ)
    (h : ∀ i ∈ s, Acts L (g i) (b i) (f i)) :
    Acts L (∑ i ∈ s, g i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Acts.one (L := L) (J := J))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Acts.sum {ι : Type} (s : Finset ι) (f : ι → ZPoly J)
    (h : ∀ i ∈ s, Acts L G B (f i)) :
    Acts L G (s.card*B) (∑ i ∈ s, f i) := by
  intro H A V v
  rw [Finset.sum_mul,mul_assoc]
  constructor
  · intro j
    rw [coeff_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi v).1 j
  intro j n
  rw [coeff_sum,Polynomial.finsetSum_coeff]
  exact L.sum _ _ fun i hi => (h i hi v).2 j n

theorem Acts.var (j : J) : Acts L 0 1 (X j) := by
  intro H A V v
  rw [mul_comm (X j),zero_add,one_mul]
  constructor
  · intro s
    rw [coeff_mul_X']
    split
    · exact v.1 _
    simp
  intro s n
  rw [coeff_mul_X']
  split
  · exact v.2 _ _
  rw [Polynomial.coeff_zero]; exact L.zero

theorem Acts.sub (p : Acts L G B P) (q : Acts L G A Q) : Acts L G (B+A) (P-Q) := by
  intro h a V v
  rw [show (P-Q)*V = P*V-Q*V by ring,add_mul]
  constructor
  · intro j
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((p v).1 j) ((q v).1 j))
  intro j n
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,Polynomial.coeff_sub]
  exact L.sub ((p v).2 j n) ((q v).2 j n)

theorem Acts.add (p : Acts L G B P) (q : Acts L G A Q) : Acts L G (B+A) (P+Q) := by
  intro h a V v
  rw [add_mul,add_mul]
  constructor
  · intro j
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ((p v).1 j) ((q v).1 j))
  intro j n
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
  obtain ⟨z,b,hz⟩ := (p v).2 j n
  obtain ⟨w,c,hw⟩ := (q v).2 j n
  exact ⟨fun i => z i+w i,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (b i) (c i)),
    by simp [add_mul,Finset.sum_add_distrib,hz,hw]⟩

theorem Acts.const {x : K} (h : smallInt B x) :
    Acts L 0 B (C (Polynomial.C x) : ZPoly J) := by
  intro H A V v
  rw [zero_add]
  constructor
  · intro s
    rw [coeff_C_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (v.1 s)
  intro s n
  rw [coeff_C_mul,Polynomial.coeff_C_mul]
  exact L.scale (v.2 s n) h

theorem Acts.z : Acts L 1 1 (C Polynomial.X : ZPoly J) := by
  intro H A V v
  rw [one_mul]
  constructor
  · intro s
    rw [coeff_C_mul]
    apply (Polynomial.natDegree_mul_le).trans
    rw [Polynomial.natDegree_X]
    exact Nat.add_le_add_left (v.1 s) _
  intro s n
  rw [coeff_C_mul]
  cases n with
  | zero => simp; exact L.zero
  | succ n => rw [Polynomial.coeff_X_mul]; exact v.2 s n
end I6B
