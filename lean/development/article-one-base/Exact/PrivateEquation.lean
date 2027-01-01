import Exact.PrivateWeights

/-! Local equations in collected coefficient form. A private variable
must actually occur, and every coefficient is bounded before evaluation. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {A Y X : Type} [CommRing A] [Algebra K A] [Fintype Y] [Fintype X]
variable {z : A} {y : Y → A} {x : X → A} {h d : ℕ}

theorem fixedStrip (z : A) (y : Y → A) (x : X → A) {P : Form Y} (p : Degrees h d P)
    {v : X → ℕ} {q : (X → ℕ) → Prop} (hq : q v) :
    aeval (assign z y) P * powers x v ∈ strip z y x h d q := by
  rw [P.as_sum,map_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  obtain ⟨le,t⟩ := p i hi
  rw [Finsupp.degree_eq_sum,Fintype.sum_option] at t
  have bound (j : Y) : i (some j) ≤ d := by
    have := single_le_sum (f:=fun a => i (some a)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option,mul_assoc]
  rw [← Algebra.smul_def]
  exact (strip z y x h d q).smul_mem _ (stripTerm (u:=fun j => i (some j)) le bound hq)

theorem fixedOnly (z : A) (y : Y → A) (x : X → A) {P : Form Y} (p : Degrees h d P) :
    aeval (assign z y) P ∈ strip z y x h d (· = 0) := by
  simpa [powers] using fixedStrip z y x p (q:=fun v => v = 0) rfl

structure PrivateEquation (z : A) (y : Y → A) (x : X → A)
    (block : X → Prop) (h d : ℕ) where
  terms : Finset (X → ℕ)
  coeffs : (X → ℕ) → Form Y
  active : ∃ v ∈ terms, v ≠ 0
  nz : ∀ v ∈ terms, coeffs v ≠ 0
  degree : ∀ v ∈ terms, Degrees h d (coeffs v)
  cap : ∀ v ∈ terms, ∀ i, v i ≤ d
  localSupport : ∀ v ∈ terms, ∀ i, ¬block i → v i = 0
  equation : (∑ v ∈ terms, aeval (assign z y) (coeffs v) * powers x v) = 0

theorem leadingPrivate {block : X → Prop} (f : PrivateEquation z y x block h d)
    {w : X → ℕ} (pos : ∀ i, 0 < w i)
    (unique : ∀ u v : X → ℕ, (∀ i, u i ≤ d) → (∀ i, v i ≤ d) → mass w u = mass w v → u = v) :
    ∃ (m : X → ℕ) (D : Form Y), D ≠ 0 ∧ Degrees h d D ∧
      (∀ j, m j ≤ d) ∧ (∀ j, ¬block j → m j = 0) ∧ 0 < mass w m ∧
      aeval (assign z y) D * powers x m ∈ strip z y x h d (fun v => mass w v < mass w m) := by
  obtain ⟨t,ht,ne⟩ := f.active
  obtain ⟨m,hm,high⟩ := exists_max_image f.terms (mass w) ⟨t,ht⟩
  refine ⟨m,f.coeffs m,f.nz m hm,f.degree m hm,f.cap m hm,f.localSupport m hm,
    (massPos pos ne).trans_le (high t ht),?_⟩
  have eq := f.equation
  rw [← sum_erase_add _ _ hm] at eq
  rw [eq_neg_of_add_eq_zero_right eq]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro v hv
  obtain ⟨diff,mem⟩ := mem_erase.mp hv
  exact fixedStrip z y x (f.degree v mem) (v:=v) (q:=fun u => mass w u < mass w m)
    (lt_of_le_of_ne (high v mem) fun e => diff (unique v m (f.cap v mem) (f.cap m hm) e))
end ArticleI
