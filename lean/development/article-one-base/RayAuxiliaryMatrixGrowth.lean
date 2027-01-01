import RayAuxiliaryIntegralEvaluation
import Mathlib.Data.Matrix.Mul

/-! Common integral clearings and archimedean bounds propagate
through products of the finite orbit matrices. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayScaledMatrixProduct_entry {L U : Type} [Field L] [Fintype U]
    (D E : L) (A B : Matrix U U L) (i j : U) :
    (D*E)*(A*B) i j = ∑ k, (D*A i k)*(E*B k j) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

theorem rayScaledMatrixProduct_integral {L U : Type} [Field L] [CharZero L] [Fintype U]
    (D E : L) (A B : Matrix U U L)
    (integralA : ∀ i j, IsIntegral ℤ (D*A i j))
    (integralB : ∀ i j, IsIntegral ℤ (E*B i j)) (i j : U) :
    IsIntegral ℤ ((D*E)*(A*B) i j) := by
  rw [rayScaledMatrixProduct_entry]
  exact IsIntegral.sum _ fun k _ => (integralA _ _).mul (integralB _ _)

theorem rayScaledMatrixProduct_norm {L U : Type} [Field L] [Fintype U]
    (D E : L) (A B : Matrix U U L) (σ : L →+* ℂ) {a b : ℝ} (ha : 0 ≤ a)
    (boundA : ∀ i j, ‖σ (D*A i j)‖ ≤ a) (boundB : ∀ i j, ‖σ (E*B i j)‖ ≤ b) (i j : U) :
    ‖σ ((D*E)*(A*B) i j)‖ ≤ (Fintype.card U : ℝ)*a*b := by
  rw [rayScaledMatrixProduct_entry, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : U, a*b := Finset.sum_le_sum (fun k _ => by
      rw [map_mul, norm_mul]
      exact mul_le_mul (boundA i k) (boundB k j) (norm_nonneg _) ha)
    _ = _ := by simp [mul_assoc]

/-- At every truncation depth the product of the one-step
denominators clears the exact cocycle matrix. The norm bound retains
the individual one-step costs. -/
theorem rayScaledMatrixIterate_bounds {L U : Type} [Field L] [CharZero L] [Fintype U] [DecidableEq U]
    [Nonempty U] (D : ℕ → L) (M A : ℕ → Matrix U U L) (σ : L →+* ℂ)
    (B : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ B n) (initial : M 0 = 1)
    (step : ∀ n, M (n+1) = M n * A n)
    (int : ∀ n i j, IsIntegral ℤ (D n*A n i j))
    (bound : ∀ n i j, ‖σ (D n*A n i j)‖ ≤ B n) :
    ∀ n i j, IsIntegral ℤ ((∏ t ∈ Finset.range n, D t) * M n i j) ∧
      ‖σ ((∏ t ∈ Finset.range n, D t) * M n i j)‖ ≤
        (Fintype.card U : ℝ)^n * ∏ t ∈ Finset.range n, B t := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [initial]
    by_cases h : i = j <;> simp [Matrix.one_apply, h, isIntegral_one, isIntegral_zero]
  | succ n ih =>
    intro i j
    rw [step, Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
    refine ⟨rayScaledMatrixProduct_integral _ _ _ _ (fun i j => (ih i j).1) (int n) i j, ?_⟩
    have nonnegProd : 0 ≤ (Fintype.card U : ℝ)^n * ∏ t ∈ Finset.range n, B t :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun t _ => nonneg t)
    refine (rayScaledMatrixProduct_norm _ _ _ _ σ nonnegProd (fun i j => (ih i j).2) (bound n) i j).trans ?_
    exact le_of_eq (by ac_rfl)

private theorem rayGeometricWeight_le (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    (∑ t ∈ Finset.range n, q^t) ≤ q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    exact (Nat.add_le_add_right ih _).trans (by
      rw [← two_mul, mul_comm 2 (q^n)]
      exact Nat.mul_le_mul_left _ hq)

private theorem rayDepth_le_power (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : n ≤ q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have qp : 0 < q^n := pow_pos (by omega) _
    calc
      n+1 ≤ q^n+q^n := Nat.add_le_add ih qp
      _ = q^n*2 := by rw [← mul_two]
      _ ≤ q^n*q := Nat.mul_le_mul_left _ hq

/-- A one-step clearing cost of B^(q^t) yields a product cost of
(card U * B)^(q^n), uniformly in the chosen depth n. -/
theorem rayScaledMatrixIterate_geometric_norm {L U : Type} [Field L] [CharZero L]
    [Fintype U] [DecidableEq U] [Nonempty U] (q : ℕ) (hq : 2 ≤ q)
    (D : ℕ → L) (M A : ℕ → Matrix U U L) (σ : L →+* ℂ) (B : ℝ) (hB : 1 ≤ B)
    (initial : M 0 = 1) (step : ∀ n, M (n+1) = M n * A n)
    (int : ∀ n i j, IsIntegral ℤ (D n*A n i j))
    (bounds : ∀ n i j, ‖σ (D n*A n i j)‖ ≤ B^(q^n)) :
    ∀ n i j, IsIntegral ℤ ((∏ t ∈ Finset.range n, D t) * M n i j) ∧
      ‖σ ((∏ t ∈ Finset.range n, D t) * M n i j)‖ ≤ ((Fintype.card U : ℝ)*B)^(q^n) := by
  intro n i j
  have Bnon : 0 ≤ B := zero_le_one.trans hB
  have card : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  obtain ⟨intM, estimate⟩ := rayScaledMatrixIterate_bounds D M A σ (fun t => B^(q^t))
    (fun _ => pow_nonneg Bnon _) initial step int bounds n i j
  refine ⟨intM, estimate.trans ?_⟩
  rw [Finset.prod_pow_eq_pow_sum, mul_pow]
  exact mul_le_mul
    (pow_le_pow_right₀ card (rayDepth_le_power q hq n))
    (pow_le_pow_right₀ hB (rayGeometricWeight_le q hq n))
    (pow_nonneg Bnon _) (pow_nonneg (zero_le_one.trans card) _)

end ArticleI.Manuscript
