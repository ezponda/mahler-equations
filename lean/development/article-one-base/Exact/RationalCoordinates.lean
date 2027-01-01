import Exact.ReciprocalWindows
import Exact.PeriodSupport
import Mathlib.RingTheory.Algebraic.Integral

/-! Rational descent without a choice of normal extension. Only the finite
support of the cleared right hand side is used to reconstruct a solution. -/
noncomputable section
namespace ArticleI
open PowerSeries
open scoped Classical
variable {S : Alphabet} {f : Series}

def rationalOp (P : MvPolynomial S ℚ) := MvPolynomial.map (algebraMap ℚ K) P
def clearedMap (hs : PrimeSet S) (P : MvPolynomial S ℚ) (M k : ℕ) :
    Series →ₗ[K] Series :=
  (LinearMap.mulLeft K (periodFactor M k)).comp (opLinear hs (rationalOp P)).choose

theorem clearedApply (hs : PrimeSet S) (P : MvPolynomial S ℚ) (M k : ℕ) (u : Series) :
    clearedMap hs P M k u = periodFactor M k * applyOp S (rationalOp P) u := by
  rw [clearedMap,LinearMap.comp_apply,(opLinear hs (rationalOp P)).choose_spec]
  rfl

theorem rationalClear (hs : PrimeSet S) (hf : SolutionOn S f) :
    ∃ (P : MvPolynomial S ℚ) (M k : ℕ) (N : Polynomial K), rationalOp P ≠ 0 ∧ 0 < M ∧
      clearedMap hs P M k f = (N : Series) := by
  obtain ⟨_,z,D,nd,a⟩ := hf
  have alg : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  obtain ⟨P,np,E,e⟩ := MvPolynomial.exists_dvd_map_of_isAlgebraic (R:=ℚ) nd
  have act : AllowedRHS (applyOp S (rationalOp P) f) := by
    rw [rationalOp,e,mul_comm,opMul hs _ _ z]
    exact allowedOp hs _ a
  obtain ⟨_,A,B,h,c⟩ := act
  obtain ⟨M,k,hm,W,w⟩ := commonPeriod B h.1 c
  have nz : rationalOp P ≠ 0 := by
    intro g
    apply np
    apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    rw [map_zero];exact g
  refine ⟨P,M,k,A*W,nz,hm,?_⟩
  rw [clearedApply,periodFactor,← Polynomial.coe_X,← Polynomial.coe_pow,← Polynomial.coe_one,
    ← Polynomial.coe_sub,← Polynomial.coe_pow,w,Polynomial.coe_mul,Polynomial.coe_mul,← h.2]
  ring

def pick (φ : K →ₗ[ℚ] ℚ) (u : Series) := mk fun n => algebraMap ℚ K (φ (coeff n u))

theorem pickCoeff (φ : K →ₗ[ℚ] ℚ) (u : Series) (n : ℕ) :
    coeff n (pick φ u) = algebraMap ℚ K (φ (coeff n u)) := by simp [pick]

theorem pickZero (φ : K →ₗ[ℚ] ℚ) (z : constantCoeff f = 0) :
    constantCoeff (pick φ f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,pickCoeff,coeff_zero_eq_constantCoeff_apply,
    z,map_zero,map_zero]

theorem pickPeriod (φ : K →ₗ[ℚ] ℚ) (M k : ℕ) (u : Series) :
    (1-X^M)^k * pick φ u = pick φ ((1-X^M)^k * u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,mul_assoc]
    apply PowerSeries.ext
    intro n
    simp only [sub_mul,one_mul,map_sub,pickCoeff,coeff_X_pow_mul']
    split <;> simp

theorem pickCleared (hs : PrimeSet S) (φ : K →ₗ[ℚ] ℚ) (P : MvPolynomial S ℚ)
    (M k : ℕ) (u : Series) :
    clearedMap hs P M k (pick φ u) = pick φ (clearedMap hs P M k u) := by
  rw [clearedApply,clearedApply,periodFactor,← pickPeriod]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [pickCoeff,applyOp,applyOp,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul,map_smul,rationalOp,MvPolynomial.coeff_map,V,V,coeff_mk,coeff_mk,pickCoeff]
  split
  · rw [smul_eq_mul,smul_eq_mul]
    conv_rhs => rw [← Algebra.smul_def,map_smul,smul_eq_mul,map_mul]
  simp

theorem clearedInjective (hs : PrimeSet S) {P : MvPolynomial S ℚ} (nz : rationalOp P ≠ 0)
    {M : ℕ} (hm : 0 < M) {k : ℕ} {u v : Series}
    (z : constantCoeff u = constantCoeff v)
    (e : clearedMap hs P M k u = clearedMap hs P M k v) : u = v := by
  have n : periodFactor M k ≠ 0 := by
    intro h
    have d := congrArg (constantCoeff (R:=K)) h
    simp [periodFactor,hm.ne'] at d
  rw [clearedApply,clearedApply] at e
  exact uniqueness hs nz z (mul_left_cancel₀ n e)

theorem pickSolution (hs : PrimeSet S) (z : constantCoeff f = 0)
    (φ : K →ₗ[ℚ] ℚ) {P : MvPolynomial S ℚ} (nz : rationalOp P ≠ 0)
    {M : ℕ} (hm : 0 < M) {k : ℕ} {N : Polynomial K}
    (e : clearedMap hs P M k f = (N : Series)) : SolutionOn S (pick φ f) := by
  have h : shortZ N.natDegree (clearedMap hs P M k (pick φ f)) := by
    rw [pickCleared,e]
    apply finiteShort
    intro i hi
    rw [pickCoeff,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hi,map_zero,map_zero]
  obtain ⟨Q,_,eq⟩ := h
  have zero := pickZero φ z
  refine ⟨hs,zero,rationalOp P,nz,opNormalized _ zero,Q,
    (1-Polynomial.X^M)^(k+1),⟨?_,?_⟩,?_⟩
  · simp [hm.ne']
  · rw [clearedApply,periodFactor] at eq
    simpa only [Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X] using eq.symm
  intro w h
  rw [Polynomial.eval₂_pow,pow_eq_zero_iff (Nat.succ_ne_zero _),Polynomial.eval₂_sub,
    Polynomial.eval₂_one,Polynomial.eval₂_pow,Polynomial.eval₂_X,sub_eq_zero] at h
  exact ⟨M,hm,h.symm⟩
end ArticleI
