import RayRegularSingularGauge
import Mathlib.Analysis.Analytic.OfScalars

/-! The value convention used in A.2 is the analytic realization in
the prescribed complex embedding. -/
namespace ArticleI.Manuscript
open scoped ENNReal NNReal

noncomputable def rayAnalyticSum (x : Series) (z : ℂ) : ℂ :=
  ∑' n, term x z n

theorem rayAnalyticSum_analyticOnDisc (x : Series) (hx : Converges x) :
    AnalyticOnNhd ℂ (rayAnalyticSum x) {z : ℂ | ‖z‖ < 1} := by
  let c (n : ℕ) := embed (PowerSeries.coeff n x)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have asSeries : rayAnalyticSum x = p.sum := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq c z).symm
  have radius (r : ℝ≥0) (hr : r < 1) : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    have castNorm : ‖((r : ℝ) : ℂ)‖ = (r : ℝ) :=
      Complex.norm_real _ |>.trans (abs_of_nonneg r.coe_nonneg)
    have h := hx ((r : ℝ) : ℂ) (by rw [castNorm]; exact_mod_cast hr)
    simpa [p, c, term, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      castNorm] using h
  have positive : 0 < p.radius :=
    (show (0 : ℝ≥0∞) < ((1/2 : ℝ≥0) : ℝ≥0∞) by norm_num).trans_le
      (radius _ (by norm_num))
  rw [asSeries]
  apply (p.hasFPowerSeriesOnBall positive).analyticOnNhd.mono
  intro z hz
  change ‖z‖ < 1 at hz
  have hz' : ‖z‖₊ < 1 := by exact_mod_cast hz
  obtain ⟨r, hrz, hr⟩ := exists_between hz'
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.coe_lt_coe.mpr hrz).trans_le (radius r hr)

theorem rayAnalyticSum_eq_value {x : Series} {α : K} {y : ℂ}
    (h : HasSum (term x (embed α)) y) : rayAnalyticSum x (embed α) = y := h.tsum_eq

end ArticleI.Manuscript
