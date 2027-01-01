import BandStatements

/-! Local support of the boundary polynomial in the band argument. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- Polynomial truncation localizes the remainder to shifts of retained band
indices. No global bound on the support of the original series is required. -/
theorem bandRemainderSupport {S : Type} (D A U B : MvPowerSeries S K)
    (w : (S →₀ ℕ) → ℝ) (add : ∀ a b, w (a+b) = w a + w b)
    (L C : ℝ) (nonneg : ∀ a, 0 ≤ w a)
    (eq : A = D * B)
    (trunc : ∀ a, MvPowerSeries.coeff a U =
      if w a < L then MvPowerSeries.coeff a B else 0)
    (upper : ∀ a, MvPowerSeries.coeff a (A-D*U) ≠ 0 → w a ≤ C)
    (allowed : (S →₀ ℕ) → Prop)
    (band : ∀ a, L ≤ w a → w a ≤ C → MvPowerSeries.coeff a B ≠ 0 → allowed a)
    {a : S →₀ ℕ} (nz : MvPowerSeries.coeff a (A-D*U) ≠ 0) :
    ∃ d b, d+b = a ∧ MvPowerSeries.coeff d D ≠ 0 ∧
      MvPowerSeries.coeff b B ≠ 0 ∧ L ≤ w b ∧ w b ≤ C ∧ allowed b := by
  classical
  have cap := upper a nz
  rw [eq, ← mul_sub, MvPowerSeries.coeff_mul] at nz
  obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  have pa : p.1 + p.2 = a := mem_antidiagonal.mp hp
  have low : L ≤ w p.2 := by
    by_contra hn
    have lt : w p.2 < L := lt_of_not_ge hn
    apply h
    simp [map_sub,trunc,lt]
  have hb : MvPowerSeries.coeff p.2 B ≠ 0 := by
    intro z
    apply h
    simp [map_sub,trunc,not_lt.mpr low,z]
  have high : w p.2 ≤ C := by
    rw [← pa,add] at cap
    linarith [nonneg p.1]
  exact ⟨p.1,p.2,pa,left_ne_zero_of_mul h,hb,low,high,band _ low high hb⟩

/-- The upper edge follows from the numerator support and the denominator
width. This removes the boundary support bound from the inputs. -/
theorem bandRemainderFromCaps {S : Type} (D A U B : MvPowerSeries S K)
    (w : (S →₀ ℕ) → ℝ) (add : ∀ a b, w (a+b) = w a + w b)
    (L E : ℝ) (nonneg : ∀ a, 0 ≤ w a)
    (eq : A = D * B)
    (trunc : ∀ a, MvPowerSeries.coeff a U =
      if w a < L then MvPowerSeries.coeff a B else 0)
    (numerator : ∀ a, MvPowerSeries.coeff a A ≠ 0 → w a ≤ L+E)
    (denominator : ∀ a, MvPowerSeries.coeff a D ≠ 0 → w a ≤ E)
    (allowed : (S →₀ ℕ) → Prop)
    (band : ∀ a, L ≤ w a → w a ≤ L+E → MvPowerSeries.coeff a B ≠ 0 → allowed a)
    {a : S →₀ ℕ} (nz : MvPowerSeries.coeff a (A-D*U) ≠ 0) :
    ∃ d b, d+b = a ∧ MvPowerSeries.coeff d D ≠ 0 ∧
      MvPowerSeries.coeff b B ≠ 0 ∧ L ≤ w b ∧ w b ≤ L+E ∧ allowed b := by
  apply bandRemainderSupport D A U B w add L (L+E) nonneg eq trunc _ allowed band nz
  intro t ht
  by_contra hn
  have ha : MvPowerSeries.coeff t A = 0 := by
    by_contra h
    exact hn (numerator t h)
  apply ht
  rw [map_sub,ha,MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_zero]
  · simp
  · intro p hp
    by_contra h
    have d := denominator p.1 (left_ne_zero_of_mul h)
    have b : w p.2 < L := by
      by_contra hb
      apply h
      simp [trunc,not_lt.mpr (le_of_not_gt hb)]
    have t_eq : p.1 + p.2 = t := mem_antidiagonal.mp hp
    apply hn
    rw [← t_eq,add]
    linarith

/-- The logarithmic weight of the manuscript is nonnegative and additive
on the actual operator exponents. -/
theorem logarithmicBandWeight {S : Alphabet} (hs : PrimeSet S) :
    (∀ a : S →₀ ℕ, 0 ≤ Real.log (index S a)) ∧
    (∀ a b : S →₀ ℕ, Real.log (index S (a+b)) =
      Real.log (index S a) + Real.log (index S b)) := by
  constructor
  · intro a
    apply Real.log_nonneg
    exact_mod_cast (indexPos hs a)
  · intro a b
    rw [indexAdd, Nat.cast_mul, Real.log_mul]
    · exact_mod_cast (indexPos hs a).ne'
    · exact_mod_cast (indexPos hs b).ne'

end ArticleI.Manuscript
