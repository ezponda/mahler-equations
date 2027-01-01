import RayLaurentAffineRigidity
import Exact.Pascal
import Mathlib.RingTheory.HahnSeries.PowerSeries

/-! Compatibility of the formal Mahler dilation with the Laurent-series
embedding, including the coefficients at negative exponents. -/
namespace ArticleI.Manuscript

open HahnSeries

set_option autoImplicit false
set_option maxHeartbeats 2700000

private theorem rayLaurentPowerSeries_negative (f : Series) (n : ℤ) (neg : n < 0) :
    (HahnSeries.ofPowerSeries ℤ K f).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg k)) neg

theorem rayLaurentDilation_powerSeries (q : ℕ) (large : 2 ≤ q) (f : Series) :
    rayLaurentDilation K q large (HahnSeries.ofPowerSeries ℤ K f) =
      HahnSeries.ofPowerSeries ℤ K (V q f) := by
  classical
  ext n
  by_cases divisible : (q : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := divisible
    have read : (rayLaurentDilation K q large (HahnSeries.ofPowerSeries ℤ K f)).coeff ((q : ℤ)*m) =
        (HahnSeries.ofPowerSeries ℤ K f).coeff m := by
      unfold rayLaurentDilation
      exact embDomain_coeff (a := m)
    rw [read]
    by_cases nonneg : 0 ≤ m
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
      rw [← Int.natCast_mul, ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff,
        V, PowerSeries.coeff_mk, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]
    · have hq : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
      have ng : m < 0 := lt_of_not_ge nonneg
      rw [rayLaurentPowerSeries_negative _ _ ng,
        rayLaurentPowerSeries_negative _ _ (mul_neg_of_pos_of_neg hq ng)]
  · have zero : (rayLaurentDilation K q large (HahnSeries.ofPowerSeries ℤ K f)).coeff n = 0 := by
      unfold rayLaurentDilation
      apply embDomain_of_notMem_range
      rintro ⟨m,rfl⟩
      exact divisible ⟨m,rfl⟩
    rw [zero]
    by_cases nonneg : 0 ≤ n
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
      have nd : ¬ q ∣ n := fun h => divisible (by exact_mod_cast h)
      rw [ofPowerSeries_apply_coeff, V, PowerSeries.coeff_mk, if_neg nd]
    · rw [rayLaurentPowerSeries_negative _ _ (lt_of_not_ge nonneg)]

end ArticleI.Manuscript
