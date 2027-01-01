import ArticleOne.I4ContactoScale
import Mathlib.Analysis.Normed.Field.Basic
open Real
namespace I4Contacto
theorem protectedGap (T : Set ℕ) {w G L : ℕ} (support : ℕ → Prop)
    (through : ∀ i, i ≤ L → support i → i ∈ T)
    (sep : ∀ a ∈ T, ∀ b ∈ T, a < b → a+G < b)
    (lead : support w) (space : w+G ≤ L) :
    ∀ j, 0 < j → j ≤ G → ¬ support (w+j) := by
  intro j hj gj bad
  have t := sep w (through w (by omega) lead) (w+j) (through _ (by omega) bad) (by omega)
  omega

theorem transferTail {L : Type*} [NormedField L] (Q R V α c tail : L)
    (w : ℕ) {A B D E T : ℝ} (identity : Q * (α^w * (c+tail)) = R * V)
    (q : exp (-A) ≤ ‖Q‖) (alpha : exp (-B) ≤ ‖α^w‖)
    (first : exp (-D) ≤ ‖c‖) (rest : ‖tail‖ ≤ exp (-T))
    (dominates : D + log 2 ≤ T) (v : ‖V‖ ≤ exp E) :
    exp (-(A+B+D+log 2+E)) ≤ ‖R‖ := by
  have r : exp (-T) ≤ exp (-D)/2 := by
    have le : -T ≤ -D - log 2 := by linarith
    have t := exp_le_exp.mpr le
    rwa [exp_sub,exp_log (by norm_num)] at t
  have low : exp (-(D+log 2)) ≤ ‖c+tail‖ := by
    rw [neg_add,← sub_eq_add_neg,exp_sub,exp_log (by norm_num)]
    linarith [norm_sub_norm_le (c+tail) tail, show ‖c+tail-tail‖ = ‖c‖ by simp,
      norm_sub_norm_le (c+tail) c, show ‖c‖ ≤ ‖c+tail‖+‖tail‖ by
        simpa using norm_sub_le (c+tail) tail]
  have z := mul_le_mul q (mul_le_mul alpha low (exp_pos _).le (norm_nonneg _))
    (mul_nonneg (exp_pos _).le (exp_pos _).le) (norm_nonneg _)
  rw [← norm_mul,← norm_mul,identity,norm_mul] at z
  apply le_of_mul_le_mul_right _ (exp_pos E)
  refine le_trans (le_of_eq ?_) (z.trans (mul_le_mul_of_nonneg_left v (norm_nonneg _)))
  rw [← exp_add,← exp_add,← exp_add]
  congr 1
  ring
