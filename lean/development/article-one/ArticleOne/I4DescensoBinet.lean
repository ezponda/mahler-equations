import ArticleOne.I4DescensoFib
import Mathlib.NumberTheory.Real.GoldenRatio
namespace I4Descenso.Fib
open Real
noncomputable section
def t := goldenRatio⁻¹
def H (n : ℕ) := t^n / (1-t^n)
def chi (n : ℕ) := t^n / (1+(t^n)^2)
theorem tp : 0 < t := inv_pos.mpr goldenRatio_pos
theorem tl : t < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio

theorem binet (n : ℕ) :
    1 / (Real.sqrt 5 * n.fib : ℝ) = t^n / (1-(-1:ℝ)^n*(t^n)^2) := by
  have eq : goldenConj = -t := by rw [t,inv_goldenRatio,neg_neg]
  have nz : t^n ≠ 0 := pow_ne_zero _ tp.ne'
  rw [coe_fib_eq, mul_div_cancel₀ _ (by positivity : Real.sqrt 5 ≠ 0),eq,
    show goldenRatio ^ n = (t^n)⁻¹ by rw [t,inv_pow,inv_inv],neg_eq_neg_one_mul t,mul_pow]
  rw [← mul_div_mul_right (1:ℝ) _ nz]
  congr 1
  · ring
  · rw [sub_mul,inv_mul_cancel₀ nz]; ring

theorem split (n : ℕ) (hn : 0 < n) :
    1 / (Real.sqrt 5 * n.fib : ℝ) =
      if Even n then H n - H (2*n) else chi n := by
  rw [binet]
  split
  · next h =>
      rw [h.neg_one_pow,one_mul,H,H,mul_comm 2 n,pow_mul]
      exact (evenSeed _ (pow_pos tp _) (pow_lt_one₀ tp.le tl hn.ne')).symm
  · next h =>
      rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_mul,sub_neg_eq_add]
      rfl
end
end I4Descenso.Fib
