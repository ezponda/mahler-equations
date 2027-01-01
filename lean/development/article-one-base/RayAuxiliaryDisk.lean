import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville

/-! A fixed nonzero analytic factor can be removed from a disc
estimate after shrinking the disc once, independently of its powers
and of all later auxiliary functions. -/

namespace ArticleI.Manuscript

open Filter Metric Set
open scoped Topology

set_option autoImplicit false

theorem rayNonzeroGerm_circleLowerBound (U : ℂ → ℂ) (analytic : AnalyticAt ℂ U 0)
    (nonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), U z = 0) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ η : ℝ, 0 < η ∧
      ∀ z ∈ sphere (0 : ℂ) r, η ≤ ‖U z‖ := by
  have avoid := analytic.eventually_eq_zero_or_eventually_ne_zero.resolve_left nonzero
  have near : {z : ℂ | U z ≠ 0 ∧ AnalyticAt ℂ U z} ∈ 𝓝[≠] (0 : ℂ) := by
    exact avoid.and (analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε, localNe⟩ := Metric.mem_nhdsWithin_iff.mp near
  let r := min ε R / 2
  have pos : 0 < r := half_pos (lt_min hε hR)
  have le : r < min ε R := half_lt_self (lt_min hε hR)
  have good (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : U z ≠ 0 ∧ AnalyticAt ℂ U z := by
    have size : dist z 0 = r := hz
    apply localNe
    refine ⟨?_, ?_⟩
    · exact size.trans_lt (le.trans_le (min_le_left _ _))
    · intro hz0
      rw [Set.mem_singleton_iff.mp hz0, dist_self] at size
      exact pos.ne' size.symm
  have compact : IsCompact (sphere (0 : ℂ) r) := isCompact_sphere _ _
  have inhabited : (sphere (0 : ℂ) r).Nonempty :=
    ⟨(r : ℂ), by simp [Metric.mem_sphere, Complex.dist_eq, abs_of_pos pos]⟩
  have cont : ContinuousOn (fun z => ‖U z‖) (sphere (0 : ℂ) r) :=
    fun z hz => (good z hz).2.continuousAt.norm.continuousWithinAt
  obtain ⟨z, hz, minimal⟩ := compact.exists_isMinOn inhabited cont
  exact ⟨r, pos, le.trans_le (min_le_right _ _), ‖U z‖, norm_pos_iff.mpr (good z hz).1,
    fun w hw => minimal hw⟩

/-- If a common factor is bounded away from zero on a circle, the
zeroth coefficient of the unfactored auxiliary is controlled by the
upper bound on the same product. The analytic identity is supplied
as a germ at the centre and extended on the common disc. -/
theorem rayAuxiliaryDisk_removeFactor (U E G : ℂ → ℂ) (j : ℕ) {r R η B : ℝ}
    (hr : 0 < r) (rr : r < R) (hη : 0 < η)
    (uAnalytic : AnalyticOnNhd ℂ U (ball (0 : ℂ) R))
    (eAnalytic : AnalyticOnNhd ℂ E (ball (0 : ℂ) R))
    (gAnalytic : AnalyticOnNhd ℂ G (ball (0 : ℂ) R))
    (eq : (fun z => U z ^ j * E z) =ᶠ[𝓝 (0 : ℂ)] G)
    (lower : ∀ z ∈ sphere (0 : ℂ) r, η ≤ ‖U z‖)
    (upper : ∀ z ∈ sphere (0 : ℂ) r, ‖G z‖ ≤ B) :
    ‖E 0‖ ≤ B / η ^ j := by
  have full : Set.EqOn (fun z => U z ^ j * E z) G (ball (0 : ℂ) R) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((uAnalytic.pow j).mul eAnalytic)
      gAnalytic (convex_ball _ _).isPreconnected (mem_ball_self (hr.trans rr)) eq
  have eb : DiffContOnCl ℂ E (ball (0 : ℂ) r) := by
    refine ⟨fun z hz => (eAnalytic z (mem_ball.mpr ((mem_ball.mp hz).trans rr))).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball _ hr.ne']
    exact fun z hz => (eAnalytic z (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt rr))).continuousAt.continuousWithinAt
  have h (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : ‖E z‖ ≤ B / η ^ j := by
    have zR : z ∈ ball (0 : ℂ) R := mem_ball.mpr ((mem_sphere.mp hz).trans_lt rr)
    have hprod := congrArg norm (full zR)
    rw [norm_mul, norm_pow] at hprod
    apply (le_div_iff₀ (pow_pos hη j)).mpr
    calc
      ‖E z‖ * η ^ j ≤ ‖E z‖ * ‖U z‖ ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le (lower z hz) j) (norm_nonneg _)
      _ = ‖G z‖ := (mul_comm _ _).trans hprod
      _ ≤ B := upper z hz
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 hr eb h

end ArticleI.Manuscript
