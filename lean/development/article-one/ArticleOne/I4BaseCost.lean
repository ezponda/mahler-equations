import ArticleOne.I4BaseScaleMod
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Filter Real Chebyshev
open scoped Classical

def pairs (k n : ℕ) := n.primesLE.filter fun q => Nat.Prime (k*q+1)
def PairSaving := ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ →
  ∀ᶠ n : ℕ in atTop, ((pairs k n).card : ℝ) * log n ≤ δ*n

theorem costDvd (T : Alphabet) (n : ℕ) : cost T n ∣ Nat.lcmUpto n := by
  apply Finset.lcm_dvd
  intro p h
  have a := (primeFactors T n p h).one_lt
  have b := (mem_Ioc.mp (mem_filter.mp h).1).2
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr (show 1 ≤ p-1 ∧ p-1 ≤ n by omega))

theorem logCost (T : Alphabet) (n : ℕ) :
    log (cost T n) ≤ psi n - theta n +
      ∑ q ∈ n.primesLE with q ∣ cost T n, log q := by
  let R := n.primesLE.filter fun q => ¬ q ∣ cost T n
  let B := ∏ q ∈ R, q
  have rp (q) (h : q ∈ R) := Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  have bp : 0 < B := prod_pos fun q h => (rp q h).pos
  have co : Nat.Coprime (cost T n) B := Nat.coprime_prod_right_iff.mpr fun q h =>
    ((rp q h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2).symm
  have bd : B ∣ Nat.lcmUpto n := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
    rw [Nat.primeFactors_lcmUpto]
    exact Finset.prod_dvd_prod_of_subset R n.primesLE id (filter_subset _ _)
  have le := Nat.le_of_dvd (Nat.lcmUpto_pos n) (co.mul_dvd_of_dvd_of_dvd (costDvd T n) bd)
  have c := costPos T n
  have l := Real.log_le_log (show (0:ℝ) < ↑(cost T n * B) by positivity)
    (show (↑(cost T n * B) : ℝ) ≤ Nat.lcmUpto n by exact_mod_cast le)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at l
  have eq : log B = ∑ q ∈ R, log q := by
    unfold B
    rw [Nat.cast_prod,log_prod]
    exact fun q h => Nat.cast_ne_zero.mpr (rp q h).ne_zero
  rw [eq] at l
  rw [psi_eq_log_lcmUpto,theta_eq_sum_primesLE_log,
    ← sum_filter_add_sum_filter_not n.primesLE (fun q => q ∣ cost T n) (fun q => log q)]
  unfold R at l
  linarith

theorem largeFactor {T : Alphabet} {n q A : ℕ} (prime : Nat.Prime q)
    (d : q ∣ cost T n) (big : n < q*A) :
    q ∈ (Icc 1 A).biUnion (fun k => pairs k n) := by
  have div : cost T n ∣ ∏ p ∈ factors T n, (p-1) :=
    Finset.lcm_dvd fun _ h => dvd_prod_of_mem _ h
  obtain ⟨p,hp,e⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff _).mp (d.trans div)
  have pr := primeFactors T n p hp
  have pn := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have a := pr.one_lt
  have qn := Nat.le_of_dvd (show 0 < p-1 by omega) e
  obtain ⟨k,hk⟩ := e
  have lo : 1 ≤ k := by
    by_contra! h
    have z : k = 0 := by omega
    rw [z,mul_zero] at hk
    omega
  have hi : k ≤ A := le_of_lt (lt_of_mul_lt_mul_left (show q*k < q*A by omega) (Nat.zero_le _))
  refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨lo,hi⟩,mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨by omega,prime⟩,?_⟩⟩
  rw [mul_comm,← hk,Nat.sub_add_cancel pr.one_le]
  exact pr

theorem splitCost (T : Alphabet) (n A : ℕ) (hn : 1 ≤ n) (ha : 0 < A) :
    log (cost T n) ≤ psi n - theta n + log 4 * (n/A : ℕ) +
      (∑ k ∈ Icc 1 A, ((pairs k n).card : ℝ) * log n) := by
  let R := n.primesLE.filter fun q => q ∣ cost T n
  let U := R.filter fun q => ¬ q ≤ n/A
  have low : (∑ q ∈ R with q ≤ n/A, log q) ≤ log 4 * (n/A : ℕ) := by
    apply le_trans _ (theta_le_log4_mul_x (Nat.cast_nonneg (n/A)))
    rw [theta_eq_sum_primesLE_log]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q h
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,
        Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp h).1).1⟩
    · intro q h _
      exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le)
  have sub : U ⊆ (Icc 1 A).biUnion fun k => pairs k n := by
    intro q h
    obtain ⟨hr,gt⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    exact largeFactor (Nat.prime_of_mem_primesLE h1) h2 (by
      by_contra! le
      exact gt ((Nat.le_div_iff_mul_le ha).mpr le))
  have hi : (∑ q ∈ U, log q) ≤ ∑ k ∈ Icc 1 A, ((pairs k n).card : ℝ) * log n := by
    calc
      _ ≤ ∑ _q ∈ U, log n := by
        apply sum_le_sum
        intro q h
        have hq := (mem_filter.mp (mem_filter.mp h).1).1
        exact log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos)
          (by exact_mod_cast Nat.le_of_mem_primesLE hq)
      _ = (U.card : ℝ)*log n := by simp
      _ ≤ ((∑ k ∈ Icc 1 A, (pairs k n).card : ℕ) : ℝ)*log n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card sub).trans card_biUnion_le)
          (log_nonneg (by exact_mod_cast hn))
      _ = _ := by rw [Nat.cast_sum,sum_mul]
  have h := logCost T n
  change _ ≤ _ + ∑ q ∈ R, log q at h
  rw [← sum_filter_add_sum_filter_not R (fun q => q ≤ n/A) (fun q => log q)] at h
  unfold U at hi
  linarith

theorem costOfSaving (sieve : PairSaving) (T : Alphabet) : LcmSmall T := by
  intro δ hd
  obtain ⟨A,hA⟩ := exists_nat_gt (log 4 / (δ/3))
  have d : 0 < δ/3 := by positivity
  have h4 : 0 < log 4 := by positivity
  have ap : (0:ℝ) < A := (div_pos h4 d).trans hA
  have ha : 0 < A := by exact_mod_cast ap
  obtain ⟨C,h⟩ := psi_sub_theta_le_mul_sqrt
  have many : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc 1 A,
      ((pairs k n).card : ℝ) * log n ≤ (δ/3/A)*n :=
    (eventually_all_finset (Icc 1 A)).mpr fun k hk =>
      sieve k (mem_Icc.mp hk).1 _ (by positivity)
  filter_upwards [many,sqrtSmall C d,eventually_ge_atTop 1] with n b c hn
  have cut : (↑(n / A) : ℝ) * A ≤ n := by exact_mod_cast Nat.div_mul_le_self n A
  have small : log 4 * (n/A : ℕ) ≤ δ/3 * n := by
    calc
      _ ≤ ((A:ℝ)*(δ/3)) * (n/A : ℕ) :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ d).mp hA).le (by positivity)
      _ = δ/3 * ((↑(n/A) : ℝ)*A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cut d.le
  have sum := Finset.sum_le_sum b
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at sum
  have eq : (A:ℝ) * (δ/3/A*n) = δ/3*n := by field_simp
  linarith [splitCost T n A hn ha,h n]

theorem spModOfSaving (sieve : PairSaving) {S : Alphabet} (hs : PrimeSet S)
    {p : ℕ} (hp : p.Prime) (out : p ∉ S) : SparseModuli S p :=
  ofLcmSmall hs hp out (costOfSaving sieve _)
end I4Base.Moduli
