import Exact.Targets
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic

/-! Section 2. A formal quotient of polynomials has a representative
regular at the origin. Artin-Rees is applied to the polynomial quotient
itself to obtain a multiplier with constant term one. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {σ : Type}

def origin (σ : Type) := RingHom.ker (constantCoeff : MvPolynomial σ K →+* K)

theorem monomialOrder (v : σ →₀ ℕ) (c : K) :
    monomial v c ∈ origin σ ^ v.degree := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i e v _ _ ih =>
    rw [add_comm,monomial_add_single,map_add,Finsupp.degree_single,pow_add]
    apply Ideal.mul_mem_mul ih
    apply Ideal.pow_mem_pow
    simp [origin]

theorem originOrder {A : MvPolynomial σ K} {n : ℕ}
    (h : ∀ v : σ →₀ ℕ, v.degree < n → A.coeff v = 0) : A ∈ origin σ ^ n := by
  rw [A.as_sum]
  apply Ideal.sum_mem
  intro v hv
  have hn : n ≤ v.degree := le_of_not_gt (fun e => mem_support_iff.mp hv (h _ e))
  exact Ideal.pow_le_pow_right hn (monomialOrder v _)

variable [Finite σ]

theorem truncateQuotient {P A : MvPolynomial σ K} {f : MvPowerSeries σ K}
    (h : (A : MvPowerSeries σ K) = P*f) (n : ℕ) :
    A - P*f.truncTotal n ∈ origin σ ^ n := by
  classical
  apply originOrder
  intro v hv
  rw [coeff_sub,sub_eq_zero,← coeff_coe A,h,MvPowerSeries.coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have e := Finset.mem_antidiagonal.mp hx
  have lt : x.2.degree < n := by
    rw [← e,map_add] at hv
    omega
  rw [MvPowerSeries.coeff_truncTotal _ lt,coeff_coe]

theorem localMultiplier {P A : MvPolynomial σ K}
    (h : (P : MvPowerSeries σ K) ∣ (A : MvPowerSeries σ K)) :
    ∃ B : MvPolynomial σ K, constantCoeff B = 1 ∧ P ∣ B*A := by
  obtain ⟨f,h⟩ := h
  let I := Ideal.span ({P} : Set (MvPolynomial σ K))
  let π := Ideal.Quotient.mk I
  have inAll : π A ∈ (⨅ n : ℕ, (origin σ)^n • ⊤ : Submodule (MvPolynomial σ K)
      (MvPolynomial σ K ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    have e : π P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have step : (A - P*f.truncTotal n) • (1 : MvPolynomial σ K ⧸ I) = π A := by
      change π (A - P*f.truncTotal n) * 1 = _
      rw [map_sub,map_mul,e,zero_mul,sub_zero,mul_one]
    rw [← step]
    exact Submodule.smul_mem_smul (truncateQuotient h n) Submodule.mem_top
  obtain ⟨r,hr⟩ := ((origin σ).mem_iInf_smul_pow_eq_bot_iff (π A)).mp inAll
  have hz : constantCoeff r.val = 0 := r.property
  refine ⟨1-r.val,by rw [map_sub,map_one,hz,sub_zero],?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π ((1-r.val)*A) = 0
  change π r.val * π A = π A at hr
  rw [map_mul,map_sub,map_one,sub_mul,one_mul,hr,sub_self]

theorem localCriterion (P A : MvPolynomial σ K) :
    (P : MvPowerSeries σ K) ∣ (A : MvPowerSeries σ K) ↔
      ∃ B : MvPolynomial σ K, constantCoeff B = 1 ∧ P ∣ B*A := by
  refine ⟨localMultiplier,?_⟩
  rintro ⟨B,hb,F,hf⟩
  have unit : IsUnit (B : MvPowerSeries σ K) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_coe,← constantCoeff_eq,hb]
    exact isUnit_one
  apply unit.dvd_mul_left.mp
  exact ⟨F,by rw [← coe_mul,← coe_mul,hf]⟩
end ArticleI
