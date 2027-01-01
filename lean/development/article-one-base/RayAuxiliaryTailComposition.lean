import RayAuxiliaryTail

/-! A common coordinate radius controls every coefficient series
of a polynomial in the matrix entries after the Taylor cutoff. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayTaylorTail_matrixComposition {Y Z L : Type} [Fintype Y] [Fintype Z] [Fintype L]
    (c : L → (Z → ℕ) → ℂ) (β : L → Y → ℕ) (D p : ℕ)
    (degree : ∀ l, (∑ i, β l i) ≤ D)
    (zero : ∀ l a, (∑ i, a i) < p → c l a = 0)
    {r s M : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (sr : s ≤ r) (large : 1 ≤ M)
    (summable : ∀ l, Summable (fun a => ‖c l a‖ * r ^ (∑ i, a i)))
    (Yval : Y → ℂ) (Zval : Z → ℂ) (matrix : ∀ i, ‖Yval i‖ ≤ M) (orbit : ∀ i, ‖Zval i‖ ≤ s) :
    ∃ value : L → ℂ,
      (∀ l, HasSum (fun a => c l a * ∏ i, Zval i ^ a i) (value l)) ∧
      ‖∑ l, (∏ i, Yval i ^ β l i) * value l‖ ≤
        (M^D * (s / r)^p) * ∑ l, ∑' a, (‖c l a‖ * r ^ (∑ i, a i)) := by
  classical
  choose v convergence bound using fun l =>
    rayTaylorTail_uniform (c l) p (zero l) hr hs sr (summable l) Zval orbit
  refine ⟨v, convergence, ?_⟩
  have product (l : L) : ‖∏ i, Yval i ^ β l i‖ ≤ M^D := by
    rw [norm_prod]
    simp only [norm_pow]
    calc
      _ ≤ ∏ i, M^β l i := Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (matrix i) _)
      _ ≤ M^D := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ large (degree l)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul, mul_assoc]
  have totals : 0 ≤ ∑' a, (‖c l a‖ * r ^ (∑ i, a i)) :=
    tsum_nonneg fun a => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  exact mul_le_mul (product l) (bound l) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans large) _)

end ArticleI.Manuscript
