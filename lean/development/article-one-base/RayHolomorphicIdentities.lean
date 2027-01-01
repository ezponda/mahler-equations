import RayHolomorphicBranch
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Uniqueness

/-! Algebraic identities survive evaluation on a holomorphic simple-root
branch. Polynomial denominators used to verify an identity may vanish
at the anchor, so they are cancelled as local identities. -/
namespace ArticleI.Manuscript
open Polynomial Filter
open scoped Topology

set_option autoImplicit false

theorem rayOrbitPolynomial_not_locallyZero {I : Type} [Fintype I] (P : MvPolynomial I K) (hn : P ≠ 0)
    (x₀ : I → ℂ) : ¬ (∀ᶠ x in 𝓝 x₀, MvPolynomial.eval₂ embed x P = 0) := by
  intro zero
  let f (x : I → ℂ) := MvPolynomial.eval₂ embed x P
  have analytic : AnalyticOnNhd ℂ f Set.univ := by
    intro x _
    have param : AnalyticAt ℂ (fun u : I → ℂ => (u,(0 : ℂ))) x :=
      analyticAt_id.prod analyticAt_const
    exact (rayOrbitPolynomial_graph_analytic P (x,0)).comp (f := fun u : I → ℂ => (u,(0 : ℂ))) (x := x) param
  have all : f = 0 := analytic.eq_of_eventuallyEq (fun _ _ => analyticAt_const) zero
  apply hn
  apply (MvPolynomial.map_injective _ embed.injective)
  rw [map_zero]
  apply MvPolynomial.funext
  intro x
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact (congrFun all x).trans ((MvPolynomial.eval x).map_zero).symm

/-- A nonzero polynomial factor cancels from a local analytic identity,
including at an anchor that is itself a zero of that factor. -/
theorem rayOrbitPolynomial_cancel_locally {I : Type} [Fintype I] (D : MvPolynomial I K) (hn : D ≠ 0)
    (x₀ : I → ℂ) (g : (I → ℂ) → ℂ) (hg : AnalyticAt ℂ g x₀)
    (product : ∀ᶠ x in 𝓝 x₀, MvPolynomial.eval₂ embed x D * g x = 0) :
    ∀ᶠ x in 𝓝 x₀, g x = 0 := by
  by_contra opposite
  have both := hg.eventually_analyticAt.and product
  obtain ⟨U, points, ho, hx⟩ := eventually_nhds_iff.mp both
  have existsPoint : ∃ t ∈ U, g t ≠ 0 := by
    by_contra sterile
    apply opposite
    filter_upwards [ho.mem_nhds hx] with t ht
    by_contra h
    exact sterile ⟨t, ht, h⟩
  obtain ⟨t, ht, ng⟩ := existsPoint
  have continuous := (points t ht).1.continuousAt
  have eventuallyNe : ∀ᶠ u in 𝓝 t, g u ≠ 0 :=
    continuous.tendsto.eventually (eventually_ne_nhds ng)
  apply rayOrbitPolynomial_not_locallyZero D hn t
  filter_upwards [ho.mem_nhds ht, eventuallyNe] with u hu ng'
  exact (mul_eq_zero.mp (points u hu).2).resolve_right ng'

/-- A polynomial identity over the rational function field in the
primitive element becomes an identity of analytic functions at
the chosen local root. Clearing an auxiliary denominator places no
extra nonvanishing hypothesis on the selected anchor. -/
theorem rayPrimitiveBranch_preserves_polynomial_id {I : Type} [Fintype I]
    (π : AlgebraicClosure (FractionRing (MvPolynomial I K)))
    (P G : Polynomial (MvPolynomial I K)) (a : MvPolynomial I K) (ha : a ≠ 0)
    (clear : P.map (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K))) =
      C (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) a) *
        minpoly (FractionRing (MvPolynomial I K)) π)
    (identity : aeval π (G.map (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)))) = 0)
    (x₀ : I → ℂ) (φ : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ φ x₀)
    (branch : ∀ᶠ x in 𝓝 x₀, (P.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0) :
    ∀ᶠ x in 𝓝 x₀, (G.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0 := by
  let R := MvPolynomial I K
  let F := FractionRing R
  let f := algebraMap R F
  let Eqn := minpoly F π
  obtain ⟨H, factor⟩ := minpoly.dvd F π identity
  obtain ⟨b, H₀, hb, clearH⟩ := rayPolynomial_clear (R := R) H
  have clearHR : H₀.map f = C (f b) * H := clearH
  have clearR : P.map f = C (f a) * Eqn := clear
  have factorR : G.map f = Eqn * H := factor
  have eq : C (a*b) * G = P * H₀ := by
    apply Polynomial.map_injective f (IsFractionRing.injective R F)
    simp only [Polynomial.map_mul, Polynomial.map_C, clearR, clearHR, factorR, map_mul]
    ring
  let g (x : I → ℂ) := (G.map (MvPolynomial.eval₂Hom embed x)).eval (φ x)
  have parametrized : AnalyticAt ℂ (fun x => (x, φ x)) x₀ := analyticAt_id.prod analytic
  have ga : AnalyticAt ℂ g x₀ :=
    (rayPrimitivePolynomial_graph_analytic G (x₀, φ x₀)).comp (f := fun x => (x, φ x)) (x := x₀) parametrized
  apply rayOrbitPolynomial_cancel_locally (a*b) (mul_ne_zero ha hb) x₀ g ga
  filter_upwards [branch] with x hx
  let ev := MvPolynomial.eval₂Hom embed x
  have evaluated := congrArg (fun Q : Polynomial R => (Q.map ev).eval (φ x)) eq
  simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at evaluated
  change ev (a*b) * g x = 0
  rw [evaluated, hx, zero_mul]

end ArticleI.Manuscript
