import RayActualAnalyticCompanion
import RayAuxiliaryExponentialComparison

/-! A common linear exponential scale for the actual analytic
companion products and their fixed monomial representation. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayAnalyticBlock_growth {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (R i j)) {ρ : ℝ} (small : ρ < 1) :
    let U (i : I) := Option (J i)
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (t : ℕ) (n : I → ℕ) (z : I → ℂ),
        (∀ i, n i ≤ k i t) → (∀ i, ‖z i‖ ≤ ρ) →
        let B : Matrix (Sigma U) (Sigma U) ℂ := Matrix.blockDiagonal'
          (fun i => rayAnalyticCompanionIterate (q i) (R i) (A i) (z i) (n i))
        ∀ i j, ‖B i j‖ ≤ Real.exp (c * (t+1)) := by
  dsimp only
  classical
  choose C hC bound using fun i => rayAnalyticCompanionIterate_closedDisc (q i)
    (by have := hq i; omega) (R i) (A i) (conv i) small
  let scale (i : I) := (Real.log (q i : ℝ))⁻¹ + E
  let rate (i : I) := Real.log (C i) * scale i
  let c := ∑ i, rate i
  have invLogPos (i : I) : 0 < (Real.log (q i : ℝ))⁻¹ := by
    exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < q i by have := hq i; omega)))
  have nonneg (i : I) : 0 ≤ rate i :=
    mul_nonneg (Real.log_nonneg (hC i)) (add_nonneg (invLogPos i).le (Nat.cast_nonneg _))
  refine ⟨c, Finset.sum_nonneg fun i _ => nonneg i, ?_⟩
  intro t n z depths inside
  rintro ⟨i,u⟩ ⟨j,v⟩
  by_cases eq : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    have disk : z i ∈ Metric.closedBall (0 : ℂ) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact inside i
    have h := bound i (z i) disk (n i) u v
    refine h.trans ?_
    have top := (abs_le.mp (error t i)).2
    have d : (n i : ℝ) ≤ scale i * ((t : ℝ)+1) := by
      have cast : (n i : ℝ) ≤ k i t := by exact_mod_cast depths i
      have ep : 0 ≤ (E : ℝ) * (t : ℝ) := by positivity
      rw [div_eq_mul_inv] at top
      dsimp [scale]
      nlinarith [invLogPos i]
    have cap : rate i ≤ c :=
      Finset.single_le_sum (f := rate) (fun j _ => nonneg j) (Finset.mem_univ _)
    calc
      _ = Real.exp ((n i : ℝ) * Real.log (C i)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos (zero_lt_one.trans_le (hC i)) _)]
      _ ≤ Real.exp (rate i * ((t : ℝ)+1)) := by
        apply Real.exp_le_exp.mpr
        dsimp [rate]
        rw [mul_comm (n i : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left d (Real.log_nonneg (hC i))
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right cap (by positivity))
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ eq, norm_zero]
    exact (Real.exp_pos _).le

/-- Bounded normalization at a fixed circle and a fixed multidegree
retain a common linear exponential bound. -/
theorem rayAnalyticNormalizedMonomial_growth {S : Type} [Fintype S] {W : Type}
    [AddCommMonoid W] (w : S → W) (d : W)
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (D : ℕ) (degree : ∀ a : RayGradeMonomials w d, a.val.sum (fun _ n => n) ≤ D)
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c) :
    let G := RayGradeMonomials w d
    ∃ rate : ℝ, 0 ≤ rate ∧
      ∀ (B : Matrix S S ℂ) (hB : RayWeightPreserving w B) (N : Matrix G G ℂ) (t : ℕ),
        (∀ i j, ‖N i j‖ ≤ C) → (∀ i j, ‖B i j‖ ≤ Real.exp (c * (t+1))) →
        ∀ i j, ‖(N * rayMonomialMatrix w d B hB) i j‖ ≤ Real.exp (rate * (t+1)) := by
  dsimp only
  obtain ⟨K₀, hK, bound⟩ := rayAnalyticMonomialMatrix_bound w d D degree
  let G := RayGradeMonomials w d
  let K₁ := (Fintype.card G + 1 : ℝ)*C*K₀
  have k1 : 1 ≤ K₁ := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg (Fintype.card G))) hC) hK
  refine ⟨Real.log K₁ + c*D, add_nonneg (Real.log_nonneg k1) (by positivity), ?_⟩
  intro B hB N t n b i j
  let A := Real.exp (c * ((t : ℝ)+1))
  have a1 : 1 ≤ A := Real.one_le_exp_iff.2 (by positivity)
  have estim := rayScaledMatrixProduct_norm 1 1 N (rayMonomialMatrix w d B hB)
    (RingHom.id ℂ) (zero_le_one.trans hC) (fun u v => by simpa using n u v)
    (fun u v => by simpa using bound B hB A a1 b u v) i j
  simp only [one_mul, RingHom.id_apply] at estim
  refine estim.trans ?_
  calc
    _ = ((Fintype.card G : ℝ) * C * K₀) * A^D := by ring
    _ ≤ K₁ * A^D := by
      have card : (Fintype.card G : ℝ) ≤ Fintype.card G + 1 := le_add_of_nonneg_right zero_le_one
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right card (zero_le_one.trans hC))
          (zero_le_one.trans hK)) (pow_nonneg (Real.exp_pos _).le _)
    _ = Real.exp (Real.log K₁ + c * D * ((t : ℝ)+1)) := by
      rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le k1)]
      dsimp [A]
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := Real.log_nonneg k1
      nlinarith

end ArticleI.Manuscript
