import RayAlgebraicGermRoot

/-! Advancing the orbit variables preserves the nonzero polynomial
of a primitive chart. The transported branch is algebraic at the
original point. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

theorem rayCoordinateAdvance_surjective {I : Type} (q d : I → ℕ) (hq : ∀ i, 0 < q i) :
    Function.Surjective (rayCoordinateAdvance q d) := by
  intro z
  choose v power using fun i => IsAlgClosed.exists_pow_nat_eq (z i) (pow_pos (hq i) (d i))
  exact ⟨v, funext power⟩

theorem rayAdvancePolynomial_inj {I : Type} (q d : I → ℕ) (hq : ∀ i, 0 < q i) :
    Function.Injective (rayAdvancePolynomial q d) := by
  intro P Q advance
  apply MvPolynomial.map_injective _ embed.injective
  apply MvPolynomial.funext
  intro z
  obtain ⟨u, rfl⟩ := rayCoordinateAdvance_surjective q d hq z
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
  change eval₂ embed (rayCoordinateAdvance q d u) P = eval₂ embed (rayCoordinateAdvance q d u) Q
  unfold rayCoordinateAdvance
  rw [← rayShiftedPolynomial_eval q d u P, ← rayShiftedPolynomial_eval q d u Q, advance]

theorem rayCoordinateAdvance_analyticAt {I : Type} [Fintype I] (q d : I → ℕ) (z : I → ℂ) :
    AnalyticAt ℂ (rayCoordinateAdvance q d) z := by
  apply analyticAt_pi_iff.2
  intro i
  let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  exact (p.analyticAt z).pow _

theorem rayAnalyticRoot_afterAdvance {I : Type} [Fintype I] (q d : I → ℕ) (hq : ∀ i, 0 < q i)
    (z₀ : I → ℂ) (P : Polynomial (MvPolynomial I K)) (nonzero : P ≠ 0)
    (φ : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ φ (rayCoordinateAdvance q d z₀))
    (root : ∀ᶠ z in 𝓝 (rayCoordinateAdvance q d z₀),
      Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) P = 0) :
    let F := FractionRing (MvPolynomial I K)
    let L := FractionRing (rayAnalyticGermRing z₀)
    letI : Algebra F L := (rayGermFunctionField z₀).toAlgebra
    IsAlgebraic F (algebraMap (rayAnalyticGermRing z₀) L
      (rayAnalyticGermOf z₀ (φ ∘ rayCoordinateAdvance q d)
        (analytic.comp (rayCoordinateAdvance_analyticAt q d z₀)))) := by
  refine rayAnalyticRoot_isAlgebraic z₀ (P.map (rayAdvancePolynomial q d))
    ((Polynomial.map_ne_zero_iff (rayAdvancePolynomial_inj q d hq)).mpr nonzero)
    (φ ∘ rayCoordinateAdvance q d) (analytic.comp (rayCoordinateAdvance_analyticAt q d z₀)) ?_
  have near := (rayCoordinateAdvance_continuous q d).continuousAt.eventually root
  filter_upwards [near] with z hz
  change Polynomial.eval₂ (eval₂Hom embed z) (φ (rayCoordinateAdvance q d z))
    (P.map (rayAdvancePolynomial q d)) = 0
  rw [Polynomial.eval₂_map]
  have evalEq : (eval₂Hom embed z).comp (rayAdvancePolynomial q d) =
      eval₂Hom embed (rayCoordinateAdvance q d z) :=
    RingHom.ext fun R => rayShiftedPolynomial_eval q d z R
  rw [evalEq]
  exact hz

end ArticleI.Manuscript
