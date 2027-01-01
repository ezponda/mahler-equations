import Core.FinitePlace
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace II105
open NumberField Real
open scoped NumberField Classical

/-- Product-formula lower bound for a nonzero algebraic integer.
Mathlib normalizes v by the ideal norm. The exponent in the
p-normalization is obtained by dividing by the local degree. -/
theorem integralLeading {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (hx : x ≠ 0) (v : FinitePlace K) (B : ℝ)
    (bound : ∀ w : InfinitePlace K, w (x : K) ≤ exp B) :
    exp (-(Module.finrank ℚ K : ℝ)*B) ≤ v (x : K) := by
  let f (w : FinitePlace K) := w (x : K)
  let g (w : FinitePlace K) := if w = v then f v else 1
  have intLe (w : FinitePlace K) : f w ≤ 1 := by
    rw [show f w = w (x : K) from rfl, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K w.maximalIdeal x
  have gf : Function.HasFiniteMulSupport g :=
    (Set.finite_singleton v).subset (by
      intro w hw
      by_contra h
      exact hw (ite_eq_right h))
  have small : (∏ᶠ w, f w) ≤ v (x : K) := by
    have le : f ≤ g := by
      intro w
      by_cases hw : w = v
      · simp [g, hw]
      · simpa [g,hw] using intLe w
    have hh := finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport_int hx)
      (fun w => apply_nonneg w _) gf le
    rw [finprod_eq_single g v (fun j hj => ite_eq_right hj)] at hh
    simpa [g,f] using hh
  have arc : (∏ w : InfinitePlace K, w (x : K)^w.mult) ≤
      exp ((Module.finrank ℚ K : ℝ)*B) := by
    refine (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) (fun w _ =>
      pow_le_pow_left₀ (apply_nonneg w _) (bound w) _)).trans_eq ?_
    simp_rw [← exp_nat_mul]
    rw [← exp_sum, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have px : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have pp := NumberField.prod_abs_eq_one px
  have nonneg : 0 ≤ ∏ᶠ w, f w :=
    finprod_nonneg (fun w => apply_nonneg w _)
  have h : 1 ≤ exp ((Module.finrank ℚ K : ℝ)*B) * v (x : K) := by
    rw [← pp]
    exact mul_le_mul arc small nonneg (exp_nonneg _)
  rw [neg_mul,exp_neg]
  exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by simpa only [mul_comm] using h)

end II105
