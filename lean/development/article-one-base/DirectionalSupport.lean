import RayRationalDescent

/-! Exact support of the inverse of a one-direction operator. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet}

/-- The embedded denominator has only its labelled powers on a ray. -/
theorem alongDirection_eq_sum (u : S →₀ ℕ) (D : Polynomial K) :
    ((alongDirection u D : MvPolynomial S K) : RowRing S) =
      ∑ n ∈ D.support, MvPowerSeries.monomial (n • u) (D.coeff n) := by
  conv_lhs => rw [← Polynomial.sum_monomial_eq D]
  change MvPolynomial.coeToMvPowerSeries.ringHom (alongDirection u _) = _
  simp only [Polynomial.sum,map_sum]
  apply sum_congr rfl
  intro n _
  rw [alongDirection,Polynomial.aeval_monomial,rayMonomial,MvPolynomial.monomial_pow,
    one_pow,MvPolynomial.algebraMap_eq,MvPolynomial.C_mul_monomial,mul_one]
  exact MvPolynomial.coe_monomial _ _

/-- Every nonzero coefficient of the inverse is on the same ray.
The direction need not be primitive and the base need not be prime. -/
theorem inverseRow_supportedOnDirection (hs : PrimeSet S) (u : S →₀ ℕ) (hu : u ≠ 0)
    (D : Polynomial K) (unit : D.coeff 0 = 1) (U : RowRing S)
    (inverse : ((alongDirection u D : MvPolynomial S K) : RowRing S)*U = 1)
    (a : S →₀ ℕ) (nz : MvPowerSeries.coeff a U ≠ 0) :
    ∃ n : ℕ, a = n • u := by
  have large : 1 < index S u := by
    have e : index S (0 : S →₀ ℕ) = 1 := by simp [index]
    have ne : index S u ≠ 1 := fun h => hu (indexInj hs (h.trans e.symm))
    exact lt_of_le_of_ne (Nat.succ_le_of_lt (indexPos hs u)) ne.symm
  have van (N : ℕ) : ∀ b : S →₀ ℕ, index S b = N → (∀ n : ℕ, b ≠ n • u) →
      MvPowerSeries.coeff b U = 0 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro b e outside
      have bn : b ≠ 0 := fun h => outside 0 (by simp [h])
      have c := congrArg (MvPowerSeries.coeff b) inverse
      rw [alongDirection_eq_sum,sum_mul,map_sum,MvPowerSeries.coeff_one,if_neg bn] at c
      have term (n : ℕ) (ne : n ≠ 0) :
          MvPowerSeries.coeff b (MvPowerSeries.monomial (n • u) (D.coeff n) * U) = 0 := by
        rw [MvPowerSeries.coeff_monomial_mul]
        split
        next le =>
          have add : n • u+(b-n • u) = b := add_tsub_cancel_of_le le
          have cmp : index S (b-n • u) < N := by
            have m : 1 < index S (n • u) := by
              rw [indexDirectionPower]
              exact one_lt_pow₀ large ne
            have en := congrArg (index S) add
            rw [indexAdd] at en
            rw [← e,← en]
            simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right m (indexPos hs (b-n • u))
          have off (i : ℕ) : b-n • u ≠ i • u := by
            intro eq
            apply outside (n+i)
            rw [add_nsmul,← eq,add]
          rw [ih _ cmp _ rfl off,mul_zero]
        next => rfl
      have zeroIn : 0 ∈ D.support := Polynomial.mem_support_iff.mpr (by rw [unit]; exact one_ne_zero)
      rw [sum_eq_single_of_mem 0 zeroIn (fun n _ h => term n h),zero_nsmul,unit,
        MvPowerSeries.monomial_zero_eq_C,map_one,one_mul] at c
      exact c
  by_contra! no
  exact nz (van _ a rfl no)

end ArticleI.Manuscript
