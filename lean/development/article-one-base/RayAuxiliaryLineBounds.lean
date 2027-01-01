import RayAuxiliaryLine
import RayActualAuxiliaryAnalyticity

/-! A single smaller line disc controls every entry of the fixed
normalizing matrix and preserves analyticity of the fixed factor. -/
namespace ArticleI.Manuscript

open Filter Metric Set
open scoped Topology BigOperators

set_option autoImplicit false

theorem rayFixedMatrix_analyticDisc {J : Type} [Fintype J] (N : ℂ → Matrix J J ℂ)
    (analytic : ∀ i j, AnalyticAt ℂ (fun z => N z i j) 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 1 ≤ C ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => N z i j) (ball (0 : ℂ) r)) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ i j, ‖N z i j‖ ≤ C := by
  classical
  have locally : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun t => N t i j) z :=
    eventually_all.2 fun i => eventually_all.2 fun j => (analytic i j).eventually_analyticAt
  obtain ⟨ε, hε, good⟩ := Metric.mem_nhds_iff.mp locally
  let r := min ε R / 2
  have rp : 0 < r := half_pos (lt_min hε hR)
  have both : r < min ε R := half_lt_self (lt_min hε hR)
  have closeGood (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) (i j : J) :
      AnalyticAt ℂ (fun t => N t i j) z := by
    apply good _ i j
    rw [mem_ball]
    exact (mem_closedBall.1 hz).trans_lt (both.trans_le (min_le_left _ _))
  choose c bounds using fun p : J × J => (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun z hz => (closeGood z hz p.1 p.2).continuousAt.continuousWithinAt)
  let C := 1 + ∑ p, max 0 (c p)
  refine ⟨r, C, rp, both.trans_le (min_le_right _ _), ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => le_max_left _ _)
  · intro i j z hz
    exact closeGood z (ball_subset_closedBall hz) i j
  · intro z hz i j
    exact ((bounds (i,j) z (ball_subset_closedBall hz)).trans (le_max_right _ _)).trans
      ((Finset.single_le_sum (f := fun p => max 0 (c p)) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ _)).trans (by dsimp [C]; linarith))

end ArticleI.Manuscript
