import ArticleOne.I4DescensoSeries
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
namespace I4Descenso.Fib
open scoped Classical

theorem necessary (T : Set ℕ)
    (scalarcells : ((Function.support (o T)).Infinite ∨ (Function.support (weight T)).Infinite) →
      Transcendental ℚ ((∑' n, (o T n:ℝ)*chi n) + ∑' n, (weight T n:ℝ)*H n))
    (alg : IsAlgebraic ℚ (∑' n : ℕ, if n ∈ T then (n.fib : ℝ)⁻¹ else 0)) :
    Tails (row T) := by
  rw [(reciprocal T).tsum_eq] at alg
  have sq : IsAlgebraic ℚ (Real.sqrt 5) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (5 : ℚ))
  have norm := isAlgebraic_iff_isIntegral.mpr ((isAlgebraic_iff_isIntegral.mp sq.inv).mul (isAlgebraic_iff_isIntegral.mp alg))
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul] at norm
  exact stabilize T (by by_contra h; exact scalarcells (.inl h) norm)
    (by by_contra h; exact scalarcells (.inr h) norm)

end I4Descenso.Fib
