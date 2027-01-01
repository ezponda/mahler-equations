import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! The Taylor tail bound on a full coordinate box. The coefficient
norm may depend on the chosen auxiliary, and the degree cutoff stays
in the exponent. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayTaylorTail_uniform {I : Type} [Fintype I] (c : (I → ℕ) → ℂ) (p : ℕ)
    (zero : ∀ a, (∑ i, a i) < p → c a = 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (sr : s ≤ r)
    (summable : Summable (fun a => ‖c a‖ * r ^ (∑ i, a i)))
    (y : I → ℂ) (h : ∀ i, ‖y i‖ ≤ s) :
    ∃ v : ℂ, HasSum (fun a => c a * ∏ i, y i ^ a i) v ∧
      ‖v‖ ≤ (s / r) ^ p * ∑' a, (‖c a‖ * r ^ (∑ i, a i)) := by
  let term (a : I → ℕ) := c a * ∏ i, y i ^ a i
  let major (a : I → ℕ) := ‖c a‖ * r ^ (∑ i, a i)
  let η := (s / r) ^ p
  have hn : 0 ≤ η := pow_nonneg (div_nonneg hs hr.le) _
  have bound (a : I → ℕ) : ‖term a‖ ≤ η * major a := by
    let d := ∑ i, a i
    by_cases small : d < p
    · simp only [term, zero a small, zero_mul, norm_zero]
      exact mul_nonneg hn (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
    · have power : s ^ d ≤ η * r ^ d := by
        have ratio : (s / r) ^ d ≤ η :=
          pow_le_pow_of_le_one (div_nonneg hs hr.le) ((div_le_one hr).mpr sr) (Nat.le_of_not_gt small)
        calc
          s ^ d = (s / r) ^ d * r ^ d := by
            rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
          _ ≤ η * r ^ d := mul_le_mul_of_nonneg_right ratio (pow_nonneg hr.le _)
      calc
        ‖term a‖ = ‖c a‖ * ∏ i, ‖y i‖ ^ a i := by
          simp [term, norm_prod, norm_pow]
        _ ≤ ‖c a‖ * s ^ d := by
          rw [show s ^ d = ∏ i, s ^ a i from (Finset.prod_pow_eq_pow_sum Finset.univ a s).symm]
          gcongr with i
          exact h i
        _ ≤ η * major a := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left power (norm_nonneg _)
  have summableNorm : Summable (fun a => ‖term a‖) :=
    (summable.mul_left η).of_nonneg_of_le (fun _ => norm_nonneg _) bound
  refine ⟨∑' a, term a, summableNorm.of_norm.hasSum, ?_⟩
  calc
    ‖∑' a, term a‖ ≤ ∑' a, ‖term a‖ := norm_tsum_le_tsum_norm summableNorm
    _ ≤ ∑' a, η * major a := summableNorm.tsum_le_tsum bound (summable.mul_left η)
    _ = _ := tsum_mul_left

end ArticleI.Manuscript
