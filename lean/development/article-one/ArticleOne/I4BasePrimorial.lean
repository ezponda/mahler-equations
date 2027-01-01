import ArticleOne.I4BaseMod
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Filter Real Chebyshev
open scoped Classical

theorem baseLog (T : Alphabet) (n : ℕ) :
    theta n ≤ log (base T n) + ∑ p ∈ T, log p := by
  have h : log (base T n) = ∑ q ∈ factors T n, log q := by
    rw [base,Nat.cast_prod,Real.log_prod]
    exact fun q hq => Nat.cast_ne_zero.mpr (primeFactors T n q hq).ne_zero
  rw [h,theta,Nat.floor_natCast]
  let A := (Ioc 0 n).filter Nat.Prime
  have eq : factors T n = A.filter (fun p => p ∉ T) := by
    ext p
    simp [factors,A,and_assoc]
  rw [eq,← sum_filter_add_sum_filter_not A (fun p => p ∉ T) (fun p => log p)]
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro p hp
    exact not_not.mp (mem_filter.mp hp).2
  · intro p _ _
    by_cases h : p = 0
    · simp [h]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem logSuccSmall {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, log ((n:ℝ)+1) ≤ δ*n := by
  have a := (Real.isLittleO_log_id_atTop.bound (show 0 < δ/2 by positivity))
  have b : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [b.eventually a,eventually_ge_atTop 1] with n hn hn1
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn1
  simp only [id,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)] at hn
  nlinarith [le_abs_self (log ((n:ℝ)+1))]

theorem sqrtSmall (c : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c * √(n:ℝ) ≤ δ*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((c/δ)^2))] with n hn
  have h : c/δ ≤ √(n:ℝ) := (le_abs_self _).trans
    ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hn))
  have t := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h) (Real.sqrt_nonneg (n:ℝ))
  nlinarith [congrArg (fun x => δ*x) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]

theorem constSmall (c : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c ≤ δ*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c/δ))] with n hn
  exact ((div_le_iff₀ hd).mp hn).trans_eq (mul_comm _ _)

theorem baseLarge (T : Alphabet) :
    ∀ᶠ n : ℕ in atTop, log 2 / 2 * n ≤ log (base T n) := by
  obtain ⟨C,h⟩ := psi_sub_theta_le_mul_sqrt
  have hp : 0 < log 2 / 6 := by positivity
  filter_upwards [logSuccSmall hp,sqrtSmall C hp,constSmall (∑ p ∈ T, log p) hp] with n a b c
  linarith [baseLog T n,psi_ge n,h n]

theorem baseStep (T : Alphabet) (n : ℕ) : base T (n+1) ≤ base T n * (n+1) := by
  have no : n+1 ∉ factors T n := by simp [factors]
  unfold base
  by_cases h : Nat.Prime (n+1) ∧ n+1 ∉ T
  · have eq : factors T (n+1) = insert (n+1) (factors T n) := by
      ext q
      simp only [factors,mem_filter,mem_Ioc,mem_insert]
      by_cases e : q = n+1
      · subst q; simp [h]
      · simp [e,show q ≤ n+1 ↔ q ≤ n by omega]
    rw [eq,prod_insert no,mul_comm]
  · have eq : factors T (n+1) = factors T n := by
      ext q
      simp only [factors,mem_filter,mem_Ioc]
      by_cases e : q = n+1
      · subst q; simp [h]
      · rw [show q ≤ n+1 ↔ q ≤ n by omega]
    rw [eq]
    exact Nat.le_mul_of_pos_right _ (by omega)
end I4Base.Moduli
