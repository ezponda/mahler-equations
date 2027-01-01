import ArticleOne.I4ContactoClearing
open ArticleI Polynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem positiveRowTest (hs : PrimeSet S) (x : S) (f : ι → Series)
    (B : ι → L → MvPolynomial S K) {n : ℕ} (g : Rot x.val)
    (prim : IsPrimitiveRoot (rootVal x.val g) (x.val^n))
    (inc : ∀ i, increment (f i) g = increment (expression S L (B i)) g)
    {s q D : ℕ} (hs' : 0 < s) (J : Finset ℕ) (m : ℕ → ℕ)
    (pr : ∀ j ∈ J, Nat.Prime j) (other : x.val ∉ J)
    (cop : Nat.Coprime q x.val) (fac : ∀ j ∈ J, j^(m j) ∣ q)
    (loss : ∀ j ∈ J, s.factorization j < m j) (width : D < s)
    (support : ∀ z : Col B, (∀ j ∈ J, j^(m j) ∣ dil B z*level (lab B z)) → s ∣ dil B z)
    (detect : ∀ w : ι → K, (∃ i, w i ≠ 0) →
      ∃ (a : L) (b : S →₀ ℕ), q ∣ index S b ∧ b x < n ∧
        (∑ i, w i • B i a).coeff b ≠ 0)
    (sep : ∀ z : Col B, lab B z = none → q ∣ dil B z →
      2*D < dil B z ∧ ∃ r, D < r ∧ r ∣ dil B z ∧
        ∀ y : Col B, lab B y = none → dil B z ≤ 2*dil B y → r ∣ dil B y) :
    rowTestZ D (fun i => increment (f i) g) := by
  intro u v du dv eq i
  choose A deg e using du
  obtain ⟨P,dp,rfl⟩ := dv
  simp_rw [← e] at eq ⊢
  by_contra z
  have nz : A i ≠ 0 := fun h => z (by rw [h]; simp)
  obtain ⟨k,hk⟩ := Polynomial.support_nonempty.mpr nz
  obtain ⟨a,b,d,lo,t⟩ := detect (fun j => (A j).coeff k)
    ⟨i,Polynomial.mem_support_iff.mp hk⟩
  apply positiveDetected hs x f B g prim inc A P hs' J m pr other cop fac loss width deg dp
    support k a b d lo t _ eq
  intro en
  rw [MvPolynomial.coeff_sum] at t
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero t
  rw [MvPolynomial.coeff_smul,smul_eq_mul] at hj
  exact sep ⟨j,a,b,MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hj)⟩ en d
