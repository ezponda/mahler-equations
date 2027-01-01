import Core.Return195
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.GCDMonoid.Finset
noncomputable section
namespace II196
open PowerSeries
open Polynomial hiding coeff C X
variable {K B : Type} [Field K]
theorem localOrder (x : K) (z : PowerSeries K) (hz : z.constantCoeff = x)
    (hu : coeff 1 z ≠ 0) (p : Polynomial K) (pn : p ≠ 0) :
    (Polynomial.aeval z p).order = (p.rootMultiplicity x : ℕ∞) := by
  obtain ⟨g,hg,ng⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
  have H : constantCoeff (Polynomial.aeval z g) = g.eval x := by
    clear hg ng
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,ha,hb,eval_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow,aeval_X,aeval_C,
        map_mul,map_pow,hz,eval_mul,eval_pow,eval_C,eval_X]
      simp
  have E : (Polynomial.aeval z g).order = ((0:ℕ) : ℕ∞) := by
    apply order_eq_nat.mpr
    rw [coeff_zero_eq_constantCoeff_apply,H]
    exact ⟨fun h => ng (dvd_iff_isRoot.mpr h),fun i hi => (Nat.not_lt_zero i hi).elim⟩
  have Z : (z - algebraMap K (PowerSeries K) x).order = ((1:ℕ) : ℕ∞) := by
    apply order_eq_nat.mpr
    change coeff 1 (z - PowerSeries.C x) ≠ 0 ∧ _
    constructor
    · simpa using hu
    intro i hi
    have : i = 0 := by omega
    subst i
    rw [coeff_zero_eq_constantCoeff_apply,map_sub,hz]
    simp
  conv_lhs => rw [hg,map_mul,map_pow,map_sub,aeval_X,aeval_C,order_mul,order_pow,Z,E]
  simp

theorem leading (x : K) (z : PowerSeries K) (hz : z.constantCoeff = x)
    (hu : coeff 1 z ≠ 0) (P : B → Polynomial K)
    (G : Polynomial K) (ng : G ≠ 0)
    (gcd : ∀ Q : Polynomial K, Q ∣ G ↔ ∀ b, Q ∣ P b) :
    let e := G.rootMultiplicity x
    (∀ b i, i < e → coeff i (Polynomial.aeval z (P b)) = 0) ∧
    ∃ b, coeff e (Polynomial.aeval z (P b)) ≠ 0 := by
  intro e
  have low (b) (h : P b ≠ 0) : e ≤ (P b).rootMultiplicity x :=
    (le_rootMultiplicity_iff h).mpr ((gcd _).mp (G.pow_rootMultiplicity_dvd x) b)
  constructor
  · intro b i hi
    by_cases h : P b = 0
    · simp [h]
    exact (order_eq_nat.mp (localOrder x z hz hu _ h)).2 i (hi.trans_le (low b h))
  by_contra! h
  apply pow_rootMultiplicity_not_dvd ng x
  apply (gcd _).mpr
  intro b
  by_cases hb : P b = 0
  · rw [hb]; exact dvd_zero _
  apply (le_rootMultiplicity_iff hb).mp
  have ne : e ≠ (P b).rootMultiplicity x := by
    intro eq
    exact (order_eq_nat.mp (localOrder x z hz hu _ hb)).1 (eq ▸ h b)
  exact lt_of_le_of_ne (low b hb) ne
end II196
