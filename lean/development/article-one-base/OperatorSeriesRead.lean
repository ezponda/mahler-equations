import OperatorSeries
import LabelledCoefficients

/-! Reading the actual Taylor coefficient from the synthesized row action. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet}

/-- The finite operator exponents at a Taylor index. -/
def operatorTerms (hs : PrimeSet S) (n : ℕ) : Finset (S →₀ ℕ) :=
  ((Set.finite_Iio (n+1)).preimage (indexInj hs).injOn).toFinset

/-- Each Taylor coefficient is the stated finite sum with the original
dilation labels. Only the normalization of the seed is required. -/
theorem operateRow_read (hs : PrimeSet S) (B : RowRing S) {g : Series}
    (zg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n (operateRow hs B g) =
      ∑ a ∈ operatorTerms hs n, MvPowerSeries.coeff a B *
        PowerSeries.coeff n (V (index S a) g) := by
  let F := inversePrefix hs (n+1) 1 B
  have cmp (a : S →₀ ℕ) : a ∈ operatorTerms hs n ↔ index S a < n+1 := by
    simp [operatorTerms]
  have entry (a : S →₀ ℕ) : F.coeff a =
      if index S a < n+1 then MvPowerSeries.coeff a B else 0 := by
    simpa only [F,mul_one] using prefixCoefficient hs (n+1) (by decide : 0 < (1:ℕ)) B a
  have first : PowerSeries.coeff n (operateRow hs B g) = PowerSeries.coeff n (applyOp S F g) := by
    by_cases zero : n = 0
    · simp only [zero,PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [operateRow_zeroCoeff,opNormalized _ zg]
    obtain ⟨b,y,hy,eq⟩ := factorIndex hs (Nat.pos_of_ne_zero zero)
    rw [eq,← profileCoeff,← profileCoeff,operateRow_profile hs B g hy,rowAction hs hy,
      MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
    apply sum_congr rfl
    intro bc hc
    have e := Finset.mem_antidiagonal.mp hc
    have le : bc.1 ≤ b := by rw [← e]; exact le_self_add
    have size : index S bc.1 < n+1 := by
      have div := (profileDivides hs hy bc.1 b).mpr le
      rw [← eq] at div
      exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) div)
    rw [MvPolynomial.coeff_coe,entry,if_pos size]
  rw [first,applyOp,map_sum]
  have subset : F.support ⊆ operatorTerms hs n := by
    intro a ha
    by_contra outside
    have nz := MvPolynomial.mem_support_iff.mp ha
    exact nz (by rw [entry,if_neg (fun h => outside ((cmp a).mpr h))])
  rw [sum_subset subset (fun a _ h => by rw [MvPolynomial.notMem_support_iff.mp h,zero_smul,map_zero])]
  apply sum_congr rfl
  intro a ha
  rw [map_smul,smul_eq_mul,entry,if_pos ((cmp a).mp ha)]

end ArticleI.Manuscript
