import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! Iteration of the simultaneous one-step estimate in Section 11.1. -/

namespace ArticleI.R2D1

/-- The window step takes one integer polynomial to a nonzero polynomial of
lower degree. If its budget and exit exponent carry to the next scale, a
simultaneously small initial polynomial would yield a small nonzero integer.
The exit exponent is the effective exponent after the window estimate. -/
theorem noSimultaneousSmallValues {ι V : Type*} (v₀ : V) (D : ℕ)
    (value : V → MvPolynomial ι ℤ → ℝ)
    (integer : ∀ c : ℤ, value v₀ (MvPolynomial.C c) = |(c : ℝ)|)
    (ρ : V → ℝ) (positive : ∀ v, 0 < ρ v) (contracting : ∀ v, ρ v < 1)
    (height : MvPolynomial ι ℤ → ℝ) (budget charge : ℕ → ℝ) (entry exit : ℕ → ℕ)
    (entryPositive : ∀ j ≤ D, 0 < entry j)
    (cost : ∀ j < D, budget j + charge j ≤ budget (j + 1))
    (spacing : ∀ j < D, entry (j + 1) ≤ exit j)
    (step : ∀ j < D, ∀ P : MvPolynomial ι ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      height P ≤ budget j → (∀ v, value v P ≤ ρ v ^ entry j) →
      ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.totalDegree < P.totalDegree ∧
        height Q ≤ height P + charge j ∧ ∀ v, value v Q ≤ ρ v ^ exit j)
    (P : MvPolynomial ι ℤ) (nonzero : P ≠ 0) (degree : P.totalDegree ≤ D)
    (size : height P ≤ budget 0) : ∃ v, ρ v ^ entry 0 < value v P := by
  have descend (n : ℕ) : ∀ j (P : MvPolynomial ι ℤ), P.totalDegree = n →
      j + n ≤ D → P ≠ 0 → height P ≤ budget j → (∀ v, value v P ≤ ρ v ^ entry j) → False := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro j P deg rooms nz size small
      by_cases zero : n = 0
      · let c := P.coeff 0
        have pc : P = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (deg.trans zero)
        have nc : c ≠ 0 := by
          intro eq
          apply nz
          rw [pc, eq, map_zero]
        have lower : (1 : ℝ) ≤ |(c : ℝ)| := by
          exact_mod_cast Int.one_le_abs nc
        have top : ρ v₀ ^ entry j < 1 :=
          pow_lt_one₀ (positive v₀).le (contracting v₀) (Nat.ne_of_gt (entryPositive j (by omega)))
        have limit := small v₀
        rw [pc, integer] at limit
        exact (not_lt_of_ge (lower.trans limit)) top
      · have next : j < D := by omega
        obtain ⟨Q, qnz, qdeg, qsize, qsmall⟩ := step j next P (by omega) (by omega) size small
        apply smaller Q.totalDegree (by omega) (j + 1) Q rfl (by omega) qnz
        · exact qsize.trans ((add_le_add size le_rfl).trans (cost j next))
        · intro v
          exact (qsmall v).trans
            (pow_le_pow_of_le_one (positive v).le (contracting v).le (spacing j next))
  by_contra! h
  exact descend P.totalDegree 0 P rfl (by omega) nonzero size h

end ArticleI.R2D1
