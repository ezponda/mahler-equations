import Exact.Expansion
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! A common period for repeated cyclotomic factors. The binomial coefficient
polynomial is used only beyond the shift, with a separate finite correction. -/
noncomputable section
namespace ArticleI
open Polynomial

theorem periodDvd (a b : ℕ) : (1 - X^a : K[X]) ∣ 1 - X^(a*b) := by
  simpa only [one_pow,pow_mul] using sub_dvd_pow_sub_pow (1 : K[X]) (X^a) b

theorem commonPeriod (D : K[X]) (h0 : D.eval 0 ≠ 0) (h : Cyclotomic D) :
    ∃ M k : ℕ, 0 < M ∧ D ∣ (1-X^M)^(k+1) := by
  let : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  by_cases hc : D.degree = 0
  · have u : IsUnit D := by
      conv => arg 1; rw [eq_C_of_degree_eq_zero hc]
      rw [isUnit_C,coeff_zero_eq_eval_zero]
      exact isUnit_iff_ne_zero.mpr h0
    exact ⟨1,0,Nat.one_pos,u.dvd⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root D hc
  obtain ⟨E,hE⟩ := dvd_iff_isRoot.mpr hw
  change D.eval w = 0 at hw
  have hn := h0
  rw [hE,eval_mul] at hn
  have he := right_ne_zero_of_mul hn
  have nz : E ≠ 0 := by intro e; simp [e] at he
  have hcycl : Cyclotomic E := by
    intro z hz
    apply h z
    rw [hE,eval₂_mul,hz,mul_zero]
  have lt : E.natDegree < D.natDegree := by
    rw [hE,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C]
    omega
  obtain ⟨M,k,hM,dvd⟩ := commonPeriod E he hcycl
  obtain ⟨m,hm,pow⟩ := h (embed w) (by rw [eval₂_at_apply,hw,map_zero])
  have e : w^m = 1 := embed.injective (by rw [map_pow,pow,map_one])
  have dw : X - C w ∣ 1 - X^m := dvd_iff_isRoot.mpr (by simp [IsRoot,e])
  refine ⟨m*M,k+1,Nat.mul_pos hm hM,?_⟩
  rw [hE,pow_succ']
  apply mul_dvd_mul (dw.trans (periodDvd m M))
  rw [Nat.mul_comm m M]
  exact dvd.trans (pow_dvd_pow_of_dvd (periodDvd M m) _)
termination_by D.natDegree

theorem prefixMem {f : Series} (hz : PowerSeries.coeff 0 f = 0) {j : ℕ}
    (h : ∀ n ≥ j, PowerSeries.coeff n f = 0) : f ∈ seedSpace := by
  suffices f = ∑ n ∈ Finset.range j, PowerSeries.coeff n f • PowerSeries.X^n by
    rw [this]
    apply Submodule.sum_mem
    intro n _
    by_cases hn : n = 0
    · simp [hn,hz]
    apply seedSpace.smul_mem
    have e := dilateMem (Nat.pos_of_ne_zero hn) (seedMem none)
    simpa [seedSequence,impulseSeed,Vexpand hn] using e
  apply PowerSeries.ext
  intro n
  by_cases hn : n < j
  · simp [PowerSeries.coeff_X_pow,hn]
  · simp [PowerSeries.coeff_X_pow,hn,h n (by omega)]

def polynomialProgression (M j : ℕ) (p : K[X]) : Series :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ j ≡ n [MOD M] then p.eval (n:K) else 0

theorem polynomialProgressionMem {M : ℕ} (hm : 0 < M) (j : ℕ) (p : K[X]) :
    polynomialProgression M j p ∈ seedSpace := by
  let : NeZero M := ⟨hm.ne'⟩
  suffices polynomialProgression M j p =
      ∑ k ∈ p.support, p.coeff k • progression M j k by
    rw [this]
    exact Submodule.sum_mem _ (fun _ _ => seedSpace.smul_mem _ (progressionMem _ _))
  apply PowerSeries.ext
  intro n
  rw [polynomialProgression,PowerSeries.coeff_mk,eval_eq_sum,Polynomial.sum_def]
  simp only [map_sum,map_smul,progression,
    PowerSeries.coeff_mk,smul_eq_mul,mul_ite,mul_zero]
  split
  · simp only
  · simp only [Finset.sum_const_zero]

def weightPolynomial (M j k : ℕ) : K[X] :=
  C (k.factorial:K)⁻¹ *
    (ascPochhammer K k).comp ((X-C (j:K))*C (M:K)⁻¹+1)

theorem weightValue {M j n : ℕ} (hj : j ≤ n) (hd : M ∣ n-j) (k : ℕ) :
    (weightPolynomial M j k).eval (n:K) = ((k+(n-j)/M).choose k : K) := by
  have e : ((n:K)-j)*(M:K)⁻¹+1 = (((n-j)/M+1 : ℕ):K) := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_div_charZero hd,Nat.cast_sub hj,div_eq_mul_inv]
  simp only [weightPolynomial,eval_mul,eval_C,eval_comp,eval_add,eval_one,eval_sub,eval_X,e,
    ascPochhammer_nat_eq_natCast_ascFactorial,Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  rw [Nat.add_comm _ k,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

def periodicInverse (M : ℕ) (hm : 0 < M) (k : ℕ) : Series :=
  PowerSeries.expand M hm.ne' (PowerSeries.invOneSubPow K (k+1)).val

theorem shiftedMem {M j : ℕ} (hm : 0 < M) (hj : 0 < j) (k : ℕ) :
    periodicInverse M hm k * PowerSeries.X^j ∈ seedSpace := by
  let g := polynomialProgression M j (weightPolynomial M j k)
  apply (Submodule.sub_mem_iff_left _ (show g ∈ seedSpace from polynomialProgressionMem hm _ _)).mp
  apply prefixMem (j:=j)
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

theorem numeratorMem {M : ℕ} (hm : 0 < M) (k : ℕ) {N : K[X]} (hn : N.coeff 0 = 0) :
    periodicInverse M hm k * (N : Series) ∈ seedSpace := by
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
  intro j _
  by_cases hj : j = 0
  · simp [hj,hn]
  rw [mul_left_comm,← PowerSeries.smul_eq_C_mul]
  exact seedSpace.smul_mem _ (shiftedMem hm (Nat.pos_of_ne_zero hj) k)

theorem rationalSeedSpace {f : Series} (h : AllowedRHS f) : f ∈ seedSpace := by
  obtain ⟨hz,N,D,⟨h0,hD⟩,hc⟩ := h
  obtain ⟨M,k,hm,E,e⟩ := commonPeriod D h0 hc
  have hN : N.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff_apply,← hD,map_mul,hz,mul_zero]
  have hEN : (E*N).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero N,hN,mul_zero]
  have hInv : periodicInverse M hm k * (((1-X^M)^(k+1) : K[X]) : Series) = 1 := by
    rw [coe_pow,coe_sub,coe_one,coe_pow,coe_X,periodicInverse,
      ← PowerSeries.expand_X M hm.ne',← map_one (PowerSeries.expand M hm.ne'),
      ← map_sub,← map_pow,← map_mul,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,Units.val_inv,map_one]
  have eq : periodicInverse M hm k * ((E*N : K[X]) : Series) = f := by
    rw [coe_mul,← hD,← mul_assoc (E : Series),← coe_mul,mul_comm E D,← e,
      ← mul_assoc,hInv,one_mul]
  exact eq ▸ numeratorMem hm k hEN
end ArticleI
