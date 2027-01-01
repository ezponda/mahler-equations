import ArticleOne.BPointwise
noncomputable section
namespace I6B
open ArticleI Real Metric
open scoped Classical
variable {k d H B : ℕ} {R : ℝ}

theorem log_envelope {A : ℂ → ℝ} {G : ℂ → ℂ} {c : ℝ} (n : ℕ)
    (pc : 1 ≤ c) (ci : CircleIntegrable A 0 R)
    (cg : CircleIntegrable (fun z => Real.log ‖G z‖) 0 R)
    (bd : ∀ z ∈ sphere (0 : ℂ) |R|, 1 ≤ A z ∧ ‖G z‖ ≤ c*(A z)^n) :
    circleAverage (fun z => Real.log ‖G z‖) 0 R ≤
      Real.log c + n*(Real.log (circleAverage A 0 R)+1) := by
  let a := circleAverage A 0 R
  have pa : 1 ≤ a := by
    have H := circleAverage_mono (circleIntegrable_const (1 : ℝ) 0 R) ci
      (fun z hz => (bd z hz).1)
    rwa [circleAverage_const] at H
  have pos : 0 < a := by linarith
  let W := (fun _ : ℂ => Real.log c) + (n : ℝ) •
    ((fun _ : ℂ => Real.log a) + a⁻¹ • A)
  have cw : CircleIntegrable W 0 R := (circleIntegrable_const _ _ _).add
    ((circleIntegrable_const _ _ _).add ci.const_smul).const_smul
  have eq : circleAverage W 0 R = Real.log c + n*(Real.log a+1) := by
    unfold W
    rw [circleAverage_add (circleIntegrable_const _ _ _)
      ((circleIntegrable_const _ _ _).add ci.const_smul).const_smul,
      circleAverage_const,circleAverage_smul,circleAverage_add (circleIntegrable_const _ _ _) ci.const_smul,
      circleAverage_const,circleAverage_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ pos.ne']
  apply (circleAverage_mono cg cw ?_).trans eq.le
  intro z hz
  obtain ⟨p,h⟩ := bd z hz
  have pz : 0 < A z := by linarith
  have cp : 0 < c := by linarith
  simp only [W,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases zero : G z = 0
  · rw [zero,norm_zero,Real.log_zero]
    have := Real.log_nonneg pc
    have := Real.log_nonneg pa
    positivity
  apply (Real.log_le_log (norm_pos_iff.mpr zero) h).trans
  rw [Real.log_mul cp.ne' (pow_ne_zero _ pz.ne'),Real.log_pow]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have H := Real.log_le_sub_one_of_pos (div_pos pz pos)
  rw [Real.log_div pz.ne' pos.ne',div_eq_inv_mul] at H
  linarith
end I6B
