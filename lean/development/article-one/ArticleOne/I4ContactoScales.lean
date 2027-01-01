import ArticleOne.I4ContactoLocation
open ArticleI Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet}
lemma allFactors {q d : ℕ} (qn : q ≠ 0)
    (h : ∀ j ∈ q.primeFactors, j^q.factorization j ∣ d) : q ∣ d := by
  by_cases z : d = 0
  · rw [z]; exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd qn z]
  intro j
  by_cases hj : j ∈ q.primeFactors
  · exact ((Nat.mem_primeFactors.mp hj).1.pow_dvd_iff_le_factorization z).mp (h j hj)
  have e : q.factorization j = 0 := (Nat.factorization_eq_zero_iff _ _).mpr (by
    simp only [Nat.mem_primeFactors,not_and] at hj
    exact or_iff_not_imp_left.mpr fun t => Or.inl (fun u => hj (not_not.mp t) u qn))
  rw [e]; exact Nat.zero_le _

lemma fiberLoss (hs : PrimeSet S) (x : S) (u : Expn S) {k a b : ℕ} (ab : a < b) (bk : b ≤ k)
    {j : ℕ} (hj : j ∈ (index S (u.erase x)^(k-a)).primeFactors) :
    (index S u ^ (k-b)).factorization j < (index S (u.erase x)^(k-a)).factorization j := by
  obtain ⟨pj,dv,_⟩ := Nat.mem_primeFactors.mp hj
  have dj := pj.dvd_of_dvd_pow dv
  have pos : 0 < (index S (u.erase x)).factorization j := by
    exact (pj.pow_dvd_iff_le_factorization (indexPos hs _).ne').mp (by simpa using dj)
  have ex : j ≠ x.val := by
    intro e
    subst j
    exact ((hs _ x.property).coprime_iff_not_dvd.mp (offAxis hs x u).2) dj
  rw [Nat.factorization_pow,Nat.factorization_pow,(offAxis hs x u).1,
    Nat.factorization_mul (pow_ne_zero _ (hs _ x.property).ne_zero) (indexPos hs _).ne',
    (hs _ x.property).factorization_pow]
  simp only [Finsupp.smul_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne ex,zero_add,smul_eq_mul]
  exact Nat.mul_lt_mul_of_pos_right (by omega) pos

lemma halfScale (hs : PrimeSet S) (x : S) (u b : Expn S) (r : ℝ)
    (wu : logWeight hs x r u = 0) {k j : ℕ} (hj : j ≤ k)
    (big : index S u ^ (k-j) ≤ 2*index S b) :
    ((k*u x : ℕ) : ℝ)*r - (j*log (index S u)+log 2) ≤ log (index S b) := by
  have pu := indexPos hs u
  have pb := indexPos hs b
  have t := log_le_log (x := (index S u:ℝ)^(k-j)) (y := 2*(index S b:ℝ))
    (by positivity) (by exact_mod_cast big)
  rw [log_pow,Nat.cast_sub hj,log_mul (by norm_num) (by positivity)] at t
  change log (index S u)-u x*r = 0 at wu
  rw [Nat.cast_mul]
  linear_combination t - (k:ℝ)*wu
theorem commonScales (hs : PrimeSet S) (x : S) (u : Expn S) (r A C H : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0)
    (pa : 0 ≤ A) (px : 0 < u x) (J : ℕ) :
    ∃ B M : ℕ, J < B ∧ ∀ k ≥ B,
      (∀ (b : Expn S) (f : ℕ), 0 < f → log f ≤ H →
        Located hs x u r A C (k*u x) b →
        index S (u.erase x)^(k-J) ∣ index S b*f →
        index S u ^ (k-B) ∣ index S b) ∧
      (∀ b : Expn S, Located hs x u r A C (k*u x) b →
        index S u ^ (k-B) ≤ 2*index S b → index S u ^ (k-M) ∣ index S b) := by
  have pos : 0 < r := (log_nonneg (by exact_mod_cast (hs _ x.property).pos : (1:ℝ) ≤ x.val)).trans_lt slope
  let L := J*log (index S (u.erase x)) + H
  obtain ⟨B₀,first⟩ := nearDivisors hs x u r A C
    (L + (L + C)/(r-log x.val)*log x.val) pos pa px
  let B := B₀+J+1
  obtain ⟨M,second⟩ := nearDivisors hs x u r A C (B*log (index S u)+log 2) pos pa px
  refine ⟨B,M,by unfold B; omega,?_⟩
  intro k hk
  constructor
  · intro b f fp fh loc dv
    have low := candidateLarge hs x u r A C H slope wu (by unfold B at hk; omega : J ≤ k)
      fp fh loc dv
    exact (pow_dvd_pow _ (show k-B ≤ k-B₀ by unfold B; omega)).trans (first k b loc low)
  · intro b loc big
    exact second k b loc (halfScale hs x u b r wu hk big)
