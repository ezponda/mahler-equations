import RayAnalyticGermField
import RayAnalytic
import RaySeparateVariables

/-! Passing from algebraic Taylor coefficients to complex analytic
relations on a disc does not create linear dependencies. -/
namespace ArticleI.Manuscript

open Filter
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem rayHasFPowerSeriesAt_zero (f : Series) (conv : Converges f) :
    HasFPowerSeriesAt (rayAnalyticSum f)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => embed (PowerSeries.coeff n f))) 0 := by
  let c (n : ℕ) := embed (PowerSeries.coeff n f)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have asSeries : rayAnalyticSum f = p.sum := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq c z).symm
  have positive : 0 < p.radius := by
    have bound : ((1/2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
      apply p.le_radius_of_summable_norm
      have normhalf : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
      have h := conv (1/2 : ℂ) (normhalf ▸ (by norm_num : (1/2 : ℝ) < 1))
      simpa [p, c, term, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        normhalf] using h
    exact (by norm_num : (0 : ℝ≥0∞) < ((1/2 : ℝ≥0) : ℝ≥0∞)).trans_le bound
  rw [asSeries]
  exact (p.hasFPowerSeriesOnBall positive).hasFPowerSeriesAt

theorem rayTaylorCoefficients_independent {J : Type} [Fintype J] (f : J → Series)
    (independent : LinearIndependent K f) :
    LinearIndependent K (fun j n => PowerSeries.coeff n (f j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a zero
  apply Fintype.linearIndependent_iff.mp independent a
  apply PowerSeries.ext
  intro n
  have evaluated := congrFun zero n
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_zero] using evaluated

theorem rayAnalyticSeries_independent {J : Type} [Fintype J] (f : J → Series)
    (conv : ∀ j, Converges (f j)) (independent : LinearIndependent K f) :
    LinearIndependent ℂ (fun j (z : {z : ℂ // ‖z‖ < 1}) => rayAnalyticSum (f j) z) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a zero j
  let c (i : J) (n : ℕ) := embed (PowerSeries.coeff n (f i))
  let p (i : J) := FormalMultilinearSeries.ofScalars ℂ (c i)
  have series (i : J) : HasFPowerSeriesAt (fun z => a i • rayAnalyticSum (f i) z) (a i • p i) 0 := by
    change HasFPowerSeriesAt (a i • rayAnalyticSum (f i)) (a i • p i) 0
    exact (rayHasFPowerSeriesAt_zero (f i) (conv i)).const_smul
  have finite (s : Finset J) :
      HasFPowerSeriesAt (∑ i ∈ s, fun z => a i • rayAnalyticSum (f i) z) (∑ i ∈ s, a i • p i) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      change HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) 0 0
      rw [← constFormalMultilinearSeries_zero]
      exact hasFPowerSeriesAt_const
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (series i).add ih
  have hp := finite Finset.univ
  have vanish : (∑ i, fun z => a i • rayAnalyticSum (f i) z) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have near : {z : ℂ | ‖z‖ < 1} ∈ 𝓝 (0 : ℂ) := by
      simpa only [Metric.ball, dist_zero_right] using (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
    filter_upwards [near] with z hz
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun zero ⟨z, hz⟩
  have hp0 := hp.eq_zero_of_eventually vanish
  have coeff (n : ℕ) : ∑ i, a i * c i n = 0 := by
    have read (s : Finset J) : ((∑ i ∈ s, a i • p i) n (fun _ => 1)) = ∑ i ∈ s, a i * c i n := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, FormalMultilinearSeries.zero_apply, ContinuousMultilinearMap.zero_apply]
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi, FormalMultilinearSeries.add_apply, FormalMultilinearSeries.smul_apply,
          ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply, ih, p,
          FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    rw [← read Finset.univ, hp0]
    rfl
  obtain ⟨row, recover⟩ := rayFiniteEvaluationRows _ (rayTaylorCoefficients_independent f independent) j
  have overComplex (i : J) : ∑ n ∈ row.support, embed (row n) * c i n = if j = i then 1 else 0 := by
    have h := congrArg embed (recover i)
    simpa only [map_sum, map_mul, c, apply_ite, map_one, map_zero] using h
  calc
    a j = ∑ i : J, a i * (if j = i then 1 else 0) := by simp
    _ = ∑ i : J, a i * (∑ n ∈ row.support, embed (row n) * c i n) := by simp only [overComplex]
    _ = ∑ n ∈ row.support, embed (row n) * (∑ i : J, a i * c i n) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl
    _ = 0 := by simp only [coeff, mul_zero, Finset.sum_const_zero]

end ArticleI.Manuscript
