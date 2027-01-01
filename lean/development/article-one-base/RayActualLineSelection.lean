import RayAuxiliaryLineBounds
import RayAuxiliaryGermAnalytic

/-! A fixed affine line and a fixed compact disc suffice to test
vanishing of the normalized germ. -/
namespace ArticleI.Manuscript

open Filter Metric
open scoped Topology

set_option autoImplicit false

theorem rayFixedOrbitLine {I J : Type} [Fintype I] [Fintype J] (ξ : I → ℂ)
    (ρ : ℝ) (inside : ∀ i, ‖ξ i‖ < ρ)
    (U : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ U ξ)
    (N : (I → ℂ) → Matrix J J ℂ)
    (analyticN : ∀ i j, AnalyticAt ℂ (fun z => N z i j) ξ) :
    (∀ (line : ℂ → I → ℂ) (r C : ℝ), line 0 = ξ → 0 < r → 1 ≤ C →
      (∀ z ∈ ball (0 : ℂ) r, ∀ i, ‖line z i‖ ≤ ρ) →
      (∀ i, AnalyticOnNhd ℂ (fun z => line z i) (ball (0 : ℂ) r)) →
      (∀ z ∈ ball (0 : ℂ) r, ∀ i j, ‖N (line z) i j‖ ≤ C) →
      (∀ i j, AnalyticOnNhd ℂ (fun z => N (line z) i j) (ball (0 : ℂ) r)) →
      AnalyticOnNhd ℂ (U ∘ line) (ball (0 : ℂ) r) →
      ∀ᶠ z in 𝓝 (0 : ℂ), U (line z) = 0) →
    ∀ᶠ z in 𝓝 ξ, U z = 0 := by
  intro lineTest
  by_contra h
  obtain ⟨v, atξ, bounded, au, nonzero⟩ := rayNonzeroGerm_affineLine ξ U analytic h ρ inside
  let L (w : ℂ) := ξ + w • v
  have anal (z : ℂ) : AnalyticAt ℂ L z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have matrixAt (i j : J) : AnalyticAt ℂ (fun z => N (L z) i j) 0 := by
    have atAnchor : L 0 = ξ := atξ
    have entry : AnalyticAt ℂ (fun w : I → ℂ => N w i j) (L 0) := by
      rw [atAnchor]
      exact analyticN i j
    exact entry.comp (f := L) (x := (0 : ℂ)) (anal 0)
  obtain ⟨r, C, rp, small, hC, nAnalytic, nBound⟩ :=
    rayFixedMatrix_analyticDisc (fun z => N (L z)) matrixAt 2 (by norm_num)
  have sub : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 2 := ball_subset_ball small.le
  apply nonzero
  refine lineTest L r C atξ rp hC ?_ ?_ nBound nAnalytic (au.mono sub)
  · intro z hz i
    exact (bounded z (sub hz) i).le
  · intro i z _
    change AnalyticAt ℂ (fun w : ℂ => ξ i + w * v i) z
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)

end ArticleI.Manuscript
