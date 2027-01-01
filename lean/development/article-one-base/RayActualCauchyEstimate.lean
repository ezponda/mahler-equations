import RayAuxiliaryGermEvaluation
import RayAuxiliaryCoefficientSums

/-! The Cauchy estimate uses the analytic evaluation of the same
Taylor remainder whose first term is evaluated arithmetically. -/
namespace ArticleI.Manuscript

open Filter Metric MvPolynomial
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem rayBidegree_analytic {Y Z : Type} [Fintype Y] [Fintype Z]
    (P : MvPolynomial Z (MvPolynomial Y K))
    (y : ℂ → Y → ℂ) (z : ℂ → Z → ℂ) (x : ℂ)
    (hy : ∀ i, AnalyticAt ℂ (fun w => y w i) x) (hz : ∀ i, AnalyticAt ℂ (fun w => z w i) x) :
    AnalyticAt ℂ (fun w => eval₂ (eval₂Hom embed (y w)) (z w) P) x := by
  classical
  conv in P => rw [P.as_sum]
  simp only [eval₂_sum, eval₂_monomial, coe_eval₂Hom]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply AnalyticAt.mul
  · conv in (P.coeff i) => rw [(P.coeff i).as_sum]
    simp only [eval₂_sum, eval₂_monomial]
    exact Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun j _ => (hy j).pow _)
  · exact Finset.analyticAt_fun_prod _ fun j _ => (hz j).pow _

/-- Under the transported truncation and the companion equation,
the entire analytic evaluation satisfies the fixed-circle bound. -/
theorem rayActualAuxiliary_cauchy {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J]
    (τ : J → K) (g : J → MvPowerSeries Z K) {d : ℕ} (p D : ℕ)
    (P : Fin (d+1) → MvPolynomial (J × J) (MvPolynomial Z K))
    (j : Fin (d+1)) (least : ∀ i, i < j → P i = 0)
    {r : ℝ} (hr : 0 < r)
    (W : Set ℕ) (U : ℂ → ℂ) (center : U 0 = 0)
    {domain gain growth : ℝ} (dom : 0 < domain) (pos : 0 < gain) (growthNonneg : 0 ≤ growth)
    (au : AnalyticOnNhd ℂ U (ball (0 : ℂ) domain))
    (nonzero : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), U w = 0)
    (Y : ℕ → ℂ → J × J → ℂ) (z : ℕ → ℂ → Z → ℂ) (v : ℕ → ℂ → J → ℂ) :
    let F := rayFormalAuxiliaryForm τ g
    let T := rayAuxiliaryTruncate p F (fun i => rayAuxiliaryPolynomialSeries (P i))
    let S := (∑ i, rayAuxiliaryPolynomialSeries (P i) * F^(i : ℕ)) -
      (T : MvPowerSeries Z (MvPolynomial (J × J) K))
    (∀ a, (MvPowerSeries.coeff a S).totalDegree ≤ D) →
    (∀ a, a.degree < p → MvPowerSeries.coeff a S = 0) →
    (∀ u, Summable (fun a : Z →₀ ℕ =>
      ‖embed ((MvPowerSeries.coeff a S).coeff u)‖ * r^(∑ i, a i))) →
    (∀ᶠ t : ℕ in atTop, t ∈ W →
      (∀ w ∈ ball (0 : ℂ) domain, ∀ i, ‖Y t w i‖ ≤ Real.exp (growth * (t+1))) ∧
      (∀ w ∈ ball (0 : ℂ) domain, ∀ i, ‖z t w i‖ ≤ Real.exp (-gain * Real.exp t)) ∧
      (∀ a, AnalyticOnNhd ℂ (fun w => Y t w a) (ball (0 : ℂ) domain)) ∧
      (∀ a, AnalyticOnNhd ℂ (fun w => z t w a) (ball (0 : ℂ) domain)) ∧
      (∀ w ∈ ball (0 : ℂ) domain, ∀ j, Summable (fun a => ‖rayMvTerm embed (z t w) (g j) a‖) ∧
        HasSum (rayMvTerm embed (z t w) (g j)) (v t w j)) ∧
      (∀ w ∈ ball (0 : ℂ) domain,
        (∑ ij : J × J, (Y t w ij * embed (τ ij.1)) * v t w ij.2) = U w) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), eval₂ (eval₂Hom embed (Y t w)) (z t w) T = 0)) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℕ in atTop, t ∈ W →
      ‖eval₂ (eval₂Hom embed (Y t 0)) (z t 0) (commAlgEquiv K (J × J) Z (P j))‖ ≤
        B * Real.exp ((growth*D) * (t + 1) - gain*p * Real.exp t) := by
  dsimp only
  intro degree zero sum tail
  have au0 := au 0 (mem_ball_self dom)
  obtain ⟨radius, size, interior, η, eta, low⟩ := rayNonzeroGerm_circleLowerBound U au0 nonzero domain dom
  let F := rayFormalAuxiliaryForm τ g
  let T := rayAuxiliaryTruncate p F (fun i => rayAuxiliaryPolynomialSeries (P i))
  let S := (∑ i, rayAuxiliaryPolynomialSeries (P i) * F^(i : ℕ)) -
    (T : MvPowerSeries Z (MvPolynomial (J × J) K))
  let value (t : ℕ) (w : ℂ) (i : Fin (d+1)) :=
    eval₂ (eval₂Hom embed (Y t w)) (z t w) (commAlgEquiv K (J × J) Z (P i))
  let truncValue (t : ℕ) (w : ℂ) := eval₂ (eval₂Hom embed (Y t w)) (z t w) T
  apply rayMvPolynomialSeries_exponentialCircles S D p hr degree zero sum (fun t => value t 0 j)
    W j.val size interior eta pos growthNonneg
  filter_upwards [tail] with t data ht
  obtain ⟨upperY, upperZ, ay, az, vals, conserved, vanished⟩ := data ht
  let E (w : ℂ) := ∑ i : Fin (d+1), value t w i * (U w)^(i.val-j.val)
  let G (w : ℂ) := (∑ i : Fin (d+1), value t w i * (U w)^i.val) - truncValue t w
  have centerE : E 0 = value t 0 j := by
    unfold E
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · simp [value, least i lt]
      · have positive : i.val - j.val ≠ 0 := Nat.sub_ne_zero_of_lt gt
        simp [center, zero_pow positive]
    · simp
  have exactSum (w : ℂ) (hw : w ∈ ball (0 : ℂ) domain) :
      HasSum (rayMvTerm (eval₂Hom embed (Y t w)) (z t w) S) (G w) := by
    simpa only [value, truncValue, G, ← conserved w hw] using
      (rayAuxiliaryRemainder_value τ g (z t w) (Y t w) (v t w) (vals w hw) p P).2
  have near : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) domain := ball_mem_nhds _ dom
  have identity : (fun w => U w ^ j.val * E w) =ᶠ[𝓝 (0 : ℂ)] G := by
    have vals' := near.mono fun w hw => vals w hw
    have factored := rayAuxiliaryRemainder_factoredGerm (𝓝 (0 : ℂ)) τ g (z t) (Y t) (v t)
      p P j least vals' vanished
    filter_upwards [near, factored] with w hw hf
    rw [← conserved w hw]
    apply HasSum.unique _ (exactSum w hw)
    simpa only [E, value, conserved w hw] using hf
  have valueAnalytic (i : Fin (d+1)) (w : ℂ) (hw : w ∈ ball (0 : ℂ) domain) :
      AnalyticAt ℂ (fun v => value t v i) w :=
    rayBidegree_analytic _ (Y t) (z t) w (fun a => ay a w hw) (fun a => az a w hw)
  have cutAnalytic (w : ℂ) (hw : w ∈ ball (0 : ℂ) domain) :
      AnalyticAt ℂ (truncValue t) w :=
    rayBidegree_analytic T (Y t) (z t) w (fun a => ay a w hw) (fun a => az a w hw)
  refine ⟨U, E, G, Y t, z t, centerE, au, ?_, ?_, identity, ?_⟩
  · intro w hw
    exact Finset.analyticAt_fun_sum _ fun i _ => (valueAnalytic i w hw).mul ((au w hw).pow _)
  · intro w hw
    exact (Finset.analyticAt_fun_sum _ fun i _ => (valueAnalytic i w hw).mul ((au w hw).pow _)).sub
      (cutAnalytic w hw)
  · intro w hw
    have inside : w ∈ ball (0 : ℂ) domain := by
      rw [mem_ball, mem_sphere.mp hw]
      exact interior
    exact ⟨low w hw, upperY w inside, upperZ w inside, exactSum w inside⟩

end ArticleI.Manuscript
