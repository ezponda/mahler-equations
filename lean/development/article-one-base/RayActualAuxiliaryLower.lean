import RayAuxiliaryIntegralEvaluation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Liouville comparison on the same matrix and reciprocal coordinates
that are evaluated by the auxiliary coefficient. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayReciprocalCoordinate_clear {L : Type} [Field L] [NumberField L]
    (b : ℕ) (hb : 2 ≤ b) {u T : ℕ} (le : u ≤ T) :
    let E := ((b^T : ℕ) : L)
    let z := (((b^u : ℕ) : L))⁻¹
    E ≠ 0 ∧ IsIntegral ℤ E ∧ IsIntegral ℤ (E*z) ∧
      ∀ σ : L →ₐ[ℚ] ℂ, ‖σ E‖ ≤ (b : ℝ)^T ∧ ‖σ (E*z)‖ ≤ (b : ℝ)^T := by
  dsimp only
  have bn : b ≠ 0 := by omega
  have divide : (((b^T : ℕ) : L) * (((b^u : ℕ) : L))⁻¹) = ((b^(T-u) : ℕ) : L) := by
    conv_lhs => rw [← Nat.sub_add_cancel le, pow_add, Nat.cast_mul]
    exact mul_inv_cancel_right₀ (by exact_mod_cast pow_ne_zero u bn) _
  refine ⟨by exact_mod_cast pow_ne_zero T bn, isIntegral_natCast _, ?_, ?_⟩
  · rw [divide]
    exact isIntegral_natCast _
  · intro σ
    constructor
    · simp
    · rw [divide]
      have cast : σ ((b^(T-u) : ℕ) : L) = ((b^(T-u) : ℕ) : ℂ) := map_natCast σ _
      rw [cast, Complex.norm_natCast, Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (Nat.sub_le _ _)

/-- The coefficient of the orbit scale in the logarithmic lower bound
is chosen before the polynomial and both its cutoffs. The factor
that depends on its coefficients remains outside the exponential. -/
theorem rayReciprocalAuxiliary_lower {L Y Z : Type} [Field L] [NumberField L]
    (b : ℕ) (hb : 2 ≤ b) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (e : ℕ) :
    ∃ rate : ℝ, 0 ≤ rate ∧
      ∀ (P : MvPolynomial Y (MvPolynomial Z L)) (c : L), c ≠ 0 →
      ∀ m H : ℕ, m ≤ H → P.totalDegree ≤ m → (∀ a, (P.coeff a).totalDegree ≤ H) →
      (∀ a u, IsIntegral ℤ (c * (P.coeff a).coeff u)) →
      ∃ constant : ℝ, 0 < constant ∧
        ∀ (T : ℕ) (x : Y → L) (u : Z → ℕ) (D : L), D ≠ 0 →
        (∀ i, u i ≤ T) → IsIntegral ℤ D → (∀ i, IsIntegral ℤ (D * x i)) →
        (∀ σ : L →ₐ[ℚ] ℂ, ‖σ D‖ ≤ B * (A^T)^e ∧
          ∀ i, ‖σ (D*x i)‖ ≤ B * (A^T)^e) →
        let value := eval₂ (eval (fun i => (((b^(u i) : ℕ) : L))⁻¹)) x P
        value ≠ 0 → ∀ σ : L →ₐ[ℚ] ℂ,
          1 / (constant * Real.exp (rate * H * T)) ≤ ‖σ value‖ := by
  let n := Module.finrank ℚ L
  let rate := (n : ℝ) * (e * Real.log A + Real.log b)
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have Apos : 0 < A := zero_lt_one.trans_le hA
  have Bpos : 0 < B := zero_lt_one.trans_le hB
  have bpos : (0 : ℝ) < b := zero_lt_one.trans_le b1
  refine ⟨rate, mul_nonneg (Nat.cast_nonneg n)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg e) (Real.log_nonneg hA)) (Real.log_nonneg b1)), ?_⟩
  intro P c hc m H le matrix orbit coeff
  obtain ⟨C, hC, lower⟩ := rayClearedBidegree_lower P c hc m H matrix orbit coeff
  let constant := C * (B^m)^n
  refine ⟨constant, by dsimp [constant]; positivity, ?_⟩
  intro T x u D dn common dInt dx bounds
  dsimp only
  intro nz σ
  let E : L := ((b^T : ℕ) : L)
  let y (i : Z) : L := (((b^(u i) : ℕ) : L))⁻¹
  have root : E ≠ 0 := by dsimp [E]; exact_mod_cast (pow_ne_zero T (show b ≠ 0 by omega))
  have clearPoint (i : Z) : IsIntegral ℤ (E*y i) :=
    (rayReciprocalCoordinate_clear (L := L) b hb (common i)).2.2.1
  have boundPoint (τ : L →ₐ[ℚ] ℂ) : ‖τ E‖ ≤ (b : ℝ)^T ∧
      ∀ i, ‖τ (E*y i)‖ ≤ (b : ℝ)^T := by
    refine ⟨by simp [E], ?_⟩
    intro i
    exact ((rayReciprocalCoordinate_clear (L := L) b hb (common i)).2.2.2 τ).2
  have evaluated := lower x y D E dn root dInt (isIntegral_natCast _) dx clearPoint
    (B*(A^T)^e) ((b : ℝ)^T) (by positivity) (pow_pos bpos _) bounds boundPoint nz σ
  refine (one_div_le_one_div_of_le (by positivity) ?_).trans evaluated
  have shifted : C * ((B * (A^T)^e)^m * ((b:ℝ)^T)^H)^n =
      constant * Real.exp ((n : ℝ) * (e * m * Real.log A + H * Real.log b) * T) := by
    dsimp [constant]
    rw [mul_pow, mul_pow, mul_pow]
    have expA : (((A^T)^e)^m)^n = Real.exp ((n : ℝ) * (e * m * Real.log A) * T) := by
      rw [← Real.exp_log (by positivity : 0 < (((A^T)^e)^m)^n)]
      simp only [Real.log_pow]
      congr 1
      ring
    have expB : ((((b : ℝ)^T)^H)^n) = Real.exp ((n : ℝ) * (H * Real.log b) * T) := by
      rw [← Real.exp_log (by positivity : 0 < (((b:ℝ)^T)^H)^n)]
      simp only [Real.log_pow]
      congr 1
      ring
    rw [expA, expB]
    have exponent : (n : ℝ) * (e * m * Real.log A) * T + n * (H * Real.log b) * T =
        n * (e * m * Real.log A + H * Real.log b) * T := by ring
    rw [← exponent, Real.exp_add]
    ring
  rw [shifted]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have nonneg : 0 ≤ Real.log A := Real.log_nonneg hA
  have compare : (m : ℝ) ≤ H := by exact_mod_cast le
  have term : (e : ℝ) * m * Real.log A ≤ e * H * Real.log A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left compare (by positivity)) nonneg
  have expr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left term (H * Real.log b)) (Nat.cast_nonneg n))
    (Nat.cast_nonneg T)
  refine expr.trans_eq ?_
  dsimp [rate]
  ring

end ArticleI.Manuscript
