import ArticleOne.BAllZeros
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
namespace I6B
open Complex Real MeasureTheory Metric
def half (w : ℂ) := w ^ ((2 : ℂ)⁻¹)

theorem half_sq {w : ℂ} (nz : w ≠ 0) : half w ^ 2 = w := by
  rw [half,Complex.cpow_def_of_ne_zero nz,sq,← Complex.exp_add,
    show Complex.log w * (2 : ℂ)⁻¹ + Complex.log w * (2 : ℂ)⁻¹ = Complex.log w by ring,
    Complex.exp_log nz]

theorem half_pos {w : ℂ} (nz : w ≠ 0) : 0 ≤ (half w).re := by
  rw [half,Complex.cpow_def_of_ne_zero nz,Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  rw [← div_eq_mul_inv,Complex.div_ofNat_im,Complex.log_im]
  exact ⟨by linarith [Complex.neg_pi_lt_arg w],by linarith [Complex.arg_le_pi w]⟩

theorem half_bound {w : ℂ} (p : 0 < w.re) :
    Real.sqrt ‖w‖ ≤ 2*(half w).re := by
  have nz : w ≠ 0 := by intro z; simp [z] at p
  have h := half_sq nz
  have E := congrArg Complex.re h
  rw [sq,Complex.mul_re] at E
  have F := congrArg norm h
  rw [norm_pow,Complex.sq_norm,Complex.normSq_apply] at F
  apply (Real.sqrt_le_iff).mpr
  exact ⟨mul_nonneg (by norm_num) (half_pos nz),by nlinarith⟩

def kernel (m : ℕ) (z : ℂ) := half ((1-z^m)⁻¹)

theorem kernel_pos {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 0 < m) :
    0 < ((1-z^m)⁻¹).re := by
  have h : 0 < (1-z^m).re := by
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hm.ne'))
  rw [Complex.inv_re,Complex.normSq_apply]
  exact div_pos h (by nlinarith [sq_nonneg (1-z^m).im])

theorem kernel_diff {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 0 < m) :
    DifferentiableAt ℂ (kernel m) z := by
  have nz : 1-z^m ≠ 0 := by
    intro h
    have H := kernel_pos hz hm
    simp [h] at H
  exact (((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow m)).inv nz).cpow_const
    (Or.inl (kernel_pos hz hm))

theorem kernel_mean {R : ℝ} (p : 0 ≤ R) (h : R < 1) {m : ℕ} (hm : 0 < m) :
    CircleIntegrable (kernel m) 0 R ∧
    circleAverage (fun z => (kernel m z).re) 0 R = 1 := by
  have E : DifferentiableOn ℂ (kernel m) (closedBall 0 |R|) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right,abs_of_nonneg p] at hz
    exact (kernel_diff (hz.trans_lt h) hm).differentiableWithinAt
  have ci : CircleIntegrable (kernel m) 0 R :=
    by simpa only [abs_of_nonneg p] using (E.continuousOn.mono sphere_subset_closedBall).circleIntegrable (abs_nonneg R)
  refine ⟨ci,?_⟩
  have H : DiffContOnCl ℂ (kernel m) (ball 0 |R|) :=
    ⟨E.mono ball_subset_closedBall,E.continuousOn.mono closure_ball_subset_closedBall⟩
  change circleAverage (Complex.reCLM ∘ kernel m) 0 R = 1
  rw [Complex.reCLM.circleAverage_comp_comm ci,H.circleAverage]
  simp [kernel,half,zero_pow hm.ne']
end I6B
