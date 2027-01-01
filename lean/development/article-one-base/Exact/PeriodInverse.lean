import Exact.BoundedSeeds

/-! The inverse of a repeated period factor applied to a numerator
of degree at most H uses no primitive dilation exceeding max H M. -/
noncomputable section
namespace ArticleI
open Polynomial

theorem prefixBound {f : Series} (hz : PowerSeries.coeff 0 f = 0) {j : ℕ}
    (h : ∀ n ≥ j, PowerSeries.coeff n f = 0) : f ∈ seedBound j := by
  suffices f = ∑ n ∈ Finset.range j, PowerSeries.coeff n f • PowerSeries.X^n by
    rw [this]
    apply Submodule.sum_mem
    intro n mem
    by_cases hn : n = 0
    · simp [hn,hz]
    apply (seedBound j).smul_mem
    have e := boundRaise (by simpa using (Finset.mem_range.mp mem).le : n*1 ≤ j) (boundDilate (Nat.pos_of_ne_zero hn) (basicBound none))
    simpa [seedSequence,impulseSeed,Vexpand hn] using e
  apply PowerSeries.ext
  intro n
  by_cases hn : n < j
  · simp [PowerSeries.coeff_X_pow,hn]
  · simp [PowerSeries.coeff_X_pow,hn,h n (by omega)]

theorem polyBound {M : ℕ} (hm : 0 < M) (j : ℕ) (p : K[X]) :
    polynomialProgression M j p ∈ seedBound M := by
  let : NeZero M := ⟨hm.ne'⟩
  suffices polynomialProgression M j p =
      ∑ k ∈ p.support, p.coeff k • progression M j k by
    rw [this]
    exact Submodule.sum_mem _ (fun _ _ => (seedBound M).smul_mem _ (progressionBound _ _))
  apply PowerSeries.ext
  intro n
  rw [polynomialProgression,PowerSeries.coeff_mk,eval_eq_sum,Polynomial.sum_def]
  simp only [map_sum,map_smul,progression,
    PowerSeries.coeff_mk,smul_eq_mul,mul_ite,mul_zero]
  split
  · simp only
  · simp only [Finset.sum_const_zero]

theorem shiftedBound {M j H : ℕ} (a : M ≤ H) (b : j ≤ H) (hm : 0 < M) (hj : 0 < j) (k : ℕ) :
    periodicInverse M hm k * PowerSeries.X^j ∈ seedBound H := by
  let g := polynomialProgression M j (weightPolynomial M j k)
  apply (Submodule.sub_mem_iff_left _ (show g ∈ seedBound H from boundRaise a (polyBound hm _ _))).mp
  apply boundRaise b
  apply prefixBound (j:=j)
  · simp [g,polynomialProgression,hj.ne']
  intro n hn
  rw [map_sub,sub_eq_zero,PowerSeries.coeff_mul_X_pow',if_pos hn,
    periodicInverse,PowerSeries.coeff_expand,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk]
  have nz := (lt_of_lt_of_le hj hn).ne'
  simp only [g,polynomialProgression,PowerSeries.coeff_mk,nz,ne_eq,not_false_eq_true,
    true_and,Nat.modEq_iff_dvd' hn]
  split
  · exact (weightValue hn (by assumption) _).symm
  · rfl

theorem numeratorBound {M H : ℕ} (a : M ≤ H) (hm : 0 < M) (k : ℕ) {N : K[X]} (b : N.natDegree ≤ H) (hn : N.coeff 0 = 0) :
    periodicInverse M hm k * (N : Series) ∈ seedBound H := by
  have e : (N : Series) = ∑ j ∈ Finset.range (N.natDegree + 1),
      (PowerSeries.C (N.coeff j) * PowerSeries.X^j) := by
    have eq := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=K)) N.as_sum_range_C_mul_X_pow
    rw [map_sum] at eq
    refine eq.trans (Finset.sum_congr rfl ?_)
    intro i _
    change ((C (N.coeff i) * X^i : K[X]) : Series) = _
    rw [coe_mul,coe_C,coe_pow,coe_X]
  rw [e,Finset.mul_sum]
  apply Submodule.sum_mem
  intro j mem
  by_cases hj : j = 0
  · simp [hj,hn]
  rw [mul_left_comm,← PowerSeries.smul_eq_C_mul]
  exact (seedBound H).smul_mem _ (shiftedBound a (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp mem)) b) hm (Nat.pos_of_ne_zero hj) k)

def periodFactor (M k : ℕ) : Series := (1-PowerSeries.X^M)^(k+1)

theorem restoreSeeds {M k H : ℕ} {f : Series} (hm : 0 < M) (a : M ≤ H)
    (hz : PowerSeries.coeff 0 f = 0) (t : shortZ H (periodFactor M k * f)) :
    f ∈ seedBound H := by
  obtain ⟨N,b,e⟩ := t
  have hn : N.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe,e,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply f,hz,mul_zero]
  have hi : periodicInverse M hm k * periodFactor M k = 1 := by
    rw [periodFactor,periodicInverse,
      ← PowerSeries.expand_X M hm.ne',← map_one (PowerSeries.expand M hm.ne'),
      ← map_sub,← map_pow,← map_mul,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,Units.val_inv,map_one]
  have z := numeratorBound a hm k b hn
  rwa [e,← mul_assoc,hi,one_mul] at z

end ArticleI
