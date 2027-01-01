import WindowSampleIntervals
import WindowHeightMargins

/-! A geometric subsequence satisfying both sieve exponents at the
same real radius used by the catalogue and row estimates. -/
namespace ArticleI.Manuscript
open Filter Finset

/-- One geometric subsequence pays the relatively short seed count
and the potentially much smaller modulus threshold. The constants
precede the exponent index. -/
theorem windowChooseSieveSubsequence (ρ δ : ℝ) (ρp : 0 < ρ) (δp : 0 < δ)
    (fstar : ℕ) (fp : 0 < fstar) :
    ∃ (r K : ℕ) (L : ℕ → ℝ), 1 < r ∧ Tendsto L atTop atTop ∧
      ∀ᶠ h : ℕ in atTop, 1 < L h ∧
        (r^h : ℝ) = (L h)^(ρ/2) ∧ (2^h : ℝ) ≤ (L h)^δ/fstar ∧
        (L h)^2 < (2:ℝ)^(K*(h+1)) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (ρ/(2*δ)) 1)
  have ap : 0 < a := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ha.le))
  let exponent : ℝ := 2*(a:ℝ)/ρ
  have exponentp : 0 < exponent := by dsimp [exponent]; positivity
  have exponentδ : 1 < exponent*δ := by
    have h := (div_lt_iff₀ (show 0 < 2*δ by positivity)).mp ((le_max_left _ _).trans_lt ha)
    have h' : (1:ℝ) < (2*(a:ℝ)*δ)/ρ := (lt_div_iff₀ ρp).mpr (by nlinarith)
    simpa [exponent,div_mul_eq_mul_div] using h'
  let r := 2^a
  let L (n : ℕ) : ℝ := ((2:ℝ)^n)^exponent
  have base : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have grow : Tendsto L atTop atTop := (tendsto_rpow_atTop exponentp).comp base
  have rp : 1 < r := one_lt_pow₀ (by decide : 1 < (2:ℕ)) ap.ne'
  obtain ⟨K,hK⟩ := exists_nat_gt (2*exponent)
  refine ⟨r,K,L,rp,grow,?_⟩
  have margin : 1/exponent < δ := (div_lt_iff₀ exponentp).mpr (by simpa only [mul_comm] using exponentδ)
  have power (n : ℕ) (e : ℝ) : (L n)^e = ((2:ℝ)^n)^(exponent*e) :=
    (Real.rpow_mul (by positivity) exponent e).symm
  have inv : exponent*(1/exponent) = 1 := by field_simp
  have half : exponent*(ρ/2) = a := by dsimp [exponent]; field_simp
  filter_upwards [(grow.eventually (windowPowerMargin fstar (1/exponent) δ margin)),
    eventually_gt_atTop (0:ℕ)] with n large np
  have fn : (0:ℝ) < fstar := by exact_mod_cast fp
  refine ⟨large.1,?_,?_,?_⟩
  · rw [power,half,Real.rpow_natCast]
    simp [r,← pow_mul,Nat.mul_comm]
  · have eq : (L n)^(1/exponent) = (2:ℝ)^n := by rw [power,inv,Real.rpow_one]
    rw [eq,mul_comm (fstar:ℝ)] at large
    exact (le_div_iff₀ fn).mpr large.2.le
  · rw [← Real.rpow_natCast (L n),power,← Real.rpow_natCast (2:ℝ),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    have np' : (0:ℝ) < n := by exact_mod_cast np
    nlinarith [mul_lt_mul_of_pos_left hK np']

end ArticleI.Manuscript
