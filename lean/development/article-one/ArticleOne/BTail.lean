import ArticleOne.BPeriodicSum
import Mathlib.Analysis.PSeries
noncomputable section
namespace I6B
open ArticleI Real
open scoped Classical
variable {S : Alphabet} {M b D T : ℕ} {δ : ℝ} {z : ℂ}

def tailConstant (D : ℕ) := ((2*(D+2)).factorial : ℝ) * ∑' n : ℕ, ((n : ℝ)^2)⁻¹

theorem exp_tail (D n : ℕ) (p : 0 < δ) (h : 1 ≤ δ^2*n) :
    (n : ℝ)^D * Real.exp (-δ*n) ≤ (2*(D+2)).factorial * ((n : ℝ)^2)⁻¹ := by
  have pn : 0 < (n : ℝ) := by
    have nz : n ≠ 0 := by intro e; norm_num [e] at h
    positivity
  have E := Real.pow_div_factorial_le_exp _ (show 0 ≤ δ*n by positivity) (2*(D+2))
  have W : (n : ℝ)^(D+2) ≤ (δ*n)^(2*(D+2)) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ pn.le
    nlinarith [mul_le_mul_of_nonneg_right h pn.le]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀
    (Real.exp_pos _) (by positivity),← pow_add,mul_comm _ (Real.exp _)]
  exact W.trans ((div_le_iff₀ (by positivity)).mp E)

theorem tail_bound (a : Weight S M b D) (hs : Bases S) (p : 0 < δ)
    (h : 1 ≤ δ^2*(2:ℝ)^T) (hz : ‖z‖ ≤ Real.exp (-δ)) :
    ∃ x : ℂ, HasSum (fun n => terms a.seq z n - terms (cutWeight a T) z n) x ∧
      ‖x‖ ≤ a.massBound*tailConstant D := by
  have pos : 0 ≤ a.massBound := by
    simpa using (norm_nonneg _).trans (a.growth 1)
  have summ := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simp only [one_div] at summ
  have su := (summ.mul_left ((2*(D+2)).factorial : ℝ)).mul_left a.massBound
  have bd (n : ℕ) : ‖terms a.seq z n - terms (cutWeight a T) z n‖ ≤
      a.massBound * ((2*(D+2)).factorial * ((n : ℝ)^2)⁻¹) := by
    by_cases sm : n < 2^T
    · simp [terms,cut_exact a hs sm]; positivity
    rw [terms,terms,cut_eq a hs]
    split
    · rw [sub_self,norm_zero]; positivity
    rw [map_zero,zero_mul,sub_zero,norm_mul,norm_pow]
    apply (mul_le_mul (a.growth n) (pow_le_pow_left₀ (norm_nonneg _) hz n)
      (by positivity) (by positivity)).trans
    rw [mul_assoc,← Real.exp_nat_mul,mul_comm (n : ℝ)]
    apply mul_le_mul_of_nonneg_left _ pos
    exact exp_tail _ _ p (h.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast le_of_not_gt sm) (sq_nonneg _)))
  have S := Summable.of_norm_bounded su bd
  refine ⟨_,S.hasSum,?_⟩
  rw [tailConstant,← tsum_mul_left,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm S.norm).trans (S.norm.tsum_le_tsum bd su)
end I6B
