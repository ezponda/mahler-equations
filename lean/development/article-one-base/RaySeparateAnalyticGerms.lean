import RayAnalyticIndependence

/-! Independent-variable products retain their independence as germs
at any point of the connected polydisc. -/
namespace ArticleI.Manuscript

open Filter
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem raySeparateAnalyticGerms {I : Type} [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → Series) (conv : ∀ i j, Converges (f i j))
    (independent : ∀ i, LinearIndependent K (f i))
    (ξ : I → ℂ) (inside : ∀ i, ‖ξ i‖ < 1)
    (a : (∀ i, J i) → ℂ)
    (zero : Germ.ofFun (l := 𝓝 ξ) (fun z => ∑ j : ∀ i, J i,
      a j * ∏ i, rayAnalyticSum (f i (j i)) (z i)) = 0) : ∀ j, a j = 0 := by
  classical
  let D : Set (I → ℂ) := Set.pi Set.univ (fun _ => Metric.ball 0 1)
  let P (z : I → ℂ) := ∑ j : ∀ i, J i, a j * ∏ i, rayAnalyticSum (f i (j i)) (z i)
  have inD {z : I → ℂ} : z ∈ D ↔ ∀ i, ‖z i‖ < 1 := by
    simp only [D, Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_ball, dist_zero_right]
  have preconnected : IsPreconnected D :=
    (convex_pi fun _ _ => convex_ball (0 : ℂ) 1).isPreconnected
  have analytic : AnalyticOnNhd ℂ P D := by
    intro z hz
    have analyticCoordinate (i : I) (j : J i) : AnalyticAt ℂ (fun u : I → ℂ => rayAnalyticSum (f i j) (u i)) z := by
      let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact (rayAnalyticSum_analyticOnDisc (f i j) (conv i j) _ (inD.mp hz i)).comp
        (f := fun u : I → ℂ => u i) (x := z) (p.analyticAt z)
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => analyticCoordinate i (j i))
  have near : P =ᶠ[𝓝 ξ] (0 : (I → ℂ) → ℂ) := Germ.coe_eq.mp zero
  have global := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq analytic analyticOnNhd_const
    preconnected (inD.mpr inside) near
  let g (i : I) (j : J i) (z : {z : ℂ // ‖z‖ < 1}) := rayAnalyticSum (f i j) z
  have li := raySeparateVariables g (fun i => rayAnalyticSeries_independent (f i) (conv i) (independent i))
  apply Fintype.linearIndependent_iff.mp li a
  funext z
  have hz : (fun i => (z i).val) ∈ D := inD.mpr (fun i => (z i).property)
  have evaluated := global hz
  change P (fun i => (z i).val) = (0 : ℂ) at evaluated
  rw [Finset.sum_apply]
  exact evaluated

end ArticleI.Manuscript
