import RayAnalyticOrbitCompatibility
import RayActualCauchyEstimate

/-! A fixed affine line through the anchor detects a nonzero
holomorphic germ. Its disc is selected before any Taylor cutoffs. -/
namespace ArticleI.Manuscript

open Filter Metric Set
open scoped Topology

set_option autoImplicit false

theorem rayNonzeroGerm_affineLine {I : Type} [Fintype I] (x : I → ℂ)
    (U : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ U x)
    (nonzero : ¬ ∀ᶠ z in 𝓝 x, U z = 0)
    (ρ : ℝ) (interior : ∀ i, ‖x i‖ < ρ) :
    ∃ v : I → ℂ,
      let L (w : ℂ) := x + w • v
      L 0 = x ∧
      (∀ w ∈ ball (0 : ℂ) 2, ∀ i, ‖L w i‖ < ρ) ∧
      AnalyticOnNhd ℂ (U ∘ L) (ball (0 : ℂ) 2) ∧
      ¬ ∀ᶠ w in 𝓝 (0 : ℂ), U (L w) = 0 := by
  classical
  have coord (i : I) : ∀ᶠ z in 𝓝 x, ‖z i‖ < ρ :=
    (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const (interior i)
  have both : ∀ᶠ z in 𝓝 x, (∀ i, ‖z i‖ < ρ) ∧ AnalyticAt ℂ U z :=
    (eventually_all.2 coord).and analytic.eventually_analyticAt
  obtain ⟨ε, hε, localGood⟩ := Metric.mem_nhds_iff.mp both
  have selected : ∃ v ∈ ball (0 : I → ℂ) (ε/2), U (x+v) ≠ 0 := by
    by_contra! h
    apply nonzero
    have ballNear : ∀ᶠ z in 𝓝 x, z ∈ ball x (ε/2) := ball_mem_nhds _ (half_pos hε)
    filter_upwards [ballNear] with z hz
    have mem : z-x ∈ ball (0 : I → ℂ) (ε/2) := by
      rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
    have eq := h (z-x) mem
    simpa [add_sub_cancel] using eq
  obtain ⟨v, vi, val⟩ := selected
  let L (w : ℂ) := x + w • v
  have stay (w : ℂ) (hw : w ∈ ball (0 : ℂ) 2) : L w ∈ ball x ε := by
    rw [mem_ball, dist_zero_right] at vi hw
    rw [mem_ball, dist_eq_norm]
    change ‖x + w • v - x‖ < ε
    rw [add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg w, norm_nonneg v]
  have line (w : ℂ) : AnalyticAt ℂ L w :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have onDisc : AnalyticOnNhd ℂ (U ∘ L) (ball (0 : ℂ) 2) :=
    fun w hw => (localGood (stay w hw)).2.comp (line w)
  refine ⟨v, by simp, fun w hw => (localGood (stay w hw)).1, onDisc, ?_⟩
  intro zero
  have equiv : U ∘ L =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) := zero
  have identity := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq onDisc
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) equiv
  have point : (1 : ℂ) ∈ ball 0 2 := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  have z := identity point
  change U (x + (1 : ℂ) • v) = 0 at z
  exact val (by rwa [one_smul] at z)

end ArticleI.Manuscript
