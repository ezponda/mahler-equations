import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! A lower bound at the prescribed embedding from an integral
clearing factor and a fixed field containing all conjugates. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayIntegralNorm_lower {L : Type} [Field L] [NumberField L]
    (x : L) (σ : L →ₐ[ℚ] ℂ) (hx : x ≠ 0) (integral : IsIntegral ℤ x)
    {B : ℝ} (bound : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ x‖ ≤ B) :
    1 ≤ ‖σ x‖ * B ^ (Module.finrank ℚ L - 1) := by
  classical
  have intNorm : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ integral
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp intNorm
  have nonzero : a ≠ 0 := by
    intro eq
    have n : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    exact n (by rw [← ha, eq, map_zero])
  have size : 1 ≤ ‖Algebra.norm ℚ x‖ := by
    rw [← ha]
    change 1 ≤ ‖(a : ℚ)‖
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
    have hn : (1 : ℤ) ≤ |a| := Int.one_le_abs nonzero
    exact_mod_cast hn
  have product : ‖Algebra.norm ℚ x‖ = ∏ τ : L →ₐ[ℚ] ℂ, ‖τ x‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
  rw [product, ← Finset.mul_prod_erase Finset.univ (fun τ : L →ₐ[ℚ] ℂ => ‖τ x‖)
    (Finset.mem_univ σ)] at size
  refine size.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    ∏ τ ∈ Finset.univ.erase σ, ‖τ x‖ ≤ ∏ _τ ∈ Finset.univ.erase σ, B :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => bound τ)
    _ = _ := by simp

/-- Apply the field norm to the cleared value and retain the actual
clearing factor at the selected embedding. -/
theorem rayClearedValueNorm_lower {L : Type} [Field L] [NumberField L]
    (x D : L) (σ : L →ₐ[ℚ] ℂ) (hx : x ≠ 0) (hD : D ≠ 0)
    (integral : IsIntegral ℤ (D * x)) {B C : ℝ} (bp : 0 < B) (cp : 0 < C)
    (bound : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ (D * x)‖ ≤ B) (clearSize : ‖σ D‖ ≤ C) :
    1 / (C * B ^ (Module.finrank ℚ L - 1)) ≤ ‖σ x‖ := by
  apply (div_le_iff₀ (mul_pos cp (pow_pos bp _))).mpr
  have estimate := rayIntegralNorm_lower (D*x) σ (mul_ne_zero hD hx) integral bound
  rw [map_mul, norm_mul] at estimate
  refine estimate.trans ?_
  rw [← mul_assoc, mul_comm (‖σ x‖) C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right clearSize (norm_nonneg _)) (pow_nonneg bp.le _)

/-- The denominator of a polynomial value at the reciprocal of an
integer is cleared at the degree of the polynomial. Any fixed
algebraic coefficient clearing is included before the evaluation. -/
theorem rayReciprocalPolynomial_integral {L : Type} [Field L] [CharZero L]
    (P : Polynomial L) (c : L) (b : ℕ) (hb : b ≠ 0) (H : ℕ)
    (degree : P.natDegree ≤ H) (coeff : ∀ i, IsIntegral ℤ (c * P.coeff i)) :
    IsIntegral ℤ ((b : L) ^ H * (c * P.eval (b : L)⁻¹)) := by
  let B : L := b
  have Bn : B ≠ 0 := by
    change (b : L) ≠ 0
    exact_mod_cast hb
  have intB : IsIntegral ℤ B := by
    simpa [B] using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (b : ℤ)))
  have expanded : B ^ H * (c * P.eval B⁻¹) =
      ∑ i ∈ P.support, B ^ (H - i) * (c * P.coeff i) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have le : i ≤ H := (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans degree
    have power : B ^ H * (B⁻¹)^i = B^(H-i) := by
      conv_lhs => rw [show H = H-i+i by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ Bn, one_pow, mul_one]
    rw [← power]
    ring
  change IsIntegral ℤ (B ^ H * (c * P.eval B⁻¹))
  rw [expanded]
  exact IsIntegral.sum _ fun i _ => (intB.pow _).mul (coeff i)

end ArticleI.Manuscript
