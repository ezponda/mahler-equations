import ArticleOne.I4BaseJointSeedBox

noncomputable section
namespace I4Base.Valuation
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet}

/-- The series before evaluating the polynomial valuation weight at a point. -/
def valuationSeries (P : MvPolynomial S K) : Series :=
  PowerSeries.mk fun n => if n = 0 then 0 else
    eval (fun p : S => (n.factorization p.val : K)) P

@[simp] theorem valuationSeries_constantCoeff (P : MvPolynomial S K) :
    PowerSeries.constantCoeff (valuationSeries P) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [valuationSeries]

theorem valuationProfile (hs : PrimeSet S) {y : ℕ} (hy : PrimitiveIndex S y)
    (P : MvPolynomial S K) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (profile S y (valuationSeries P)) = eval (fun p => (a p : K)) P := by
  have exponents : (fun p : S => ((index S a * y).factorization p.val : K)) =
      fun p => (a p : K) := by
    funext p
    rw [Nat.factorization_mul (indexPos hs a).ne' hy.1.ne', Finsupp.add_apply,
      indexFactor hs, Nat.factorization_eq_zero_of_not_dvd (hy.2 p), add_zero]
  rw [profileCoeff, valuationSeries, PowerSeries.coeff_mk,
    ite_eq_right (Nat.mul_ne_zero (indexPos hs a).ne' hy.1.ne'), exponents]

theorem valuationProfile_afterOperator (hs : PrimeSet S) {y : ℕ} (hy : PrimitiveIndex S y)
    (D P : MvPolynomial S K) :
    profile S y (applyOp S D (valuationSeries P)) =
      (D : RowRing S) * (show RowRing S from fun a => eval (fun p => (a p : K)) P) := by
  rw [rowAction hs hy]
  congr 1
  ext1 a
  exact valuationProfile hs hy P a

theorem valuationSeries_constant (c : K) :
    valuationSeries (C c : MvPolynomial S K) =
      c • basisSeed (some SeedBox.conductorOne) := by
  ext n
  rw [valuationSeries,PowerSeries.coeff_mk, PowerSeries.coeff_smul, SeedBox.conductorOneSeed]
  by_cases hn : n = 0 <;> simp [hn]

end I4Base.Valuation
