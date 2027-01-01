import RayPrimitiveBranch
import Exact.Targets
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Local holomorphic branches at a simple specialized root. The
implicit function theorem is used at analytic regularity. -/
namespace ArticleI.Manuscript
open Polynomial Filter
open scoped Topology ContDiff

set_option autoImplicit false

theorem rayLocalBranch_of_parametricAnalytic {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (P : E → Polynomial ℂ) (x₀ : E) (y₀ : ℂ)
    (analytic : AnalyticAt ℂ (fun u : E × ℂ => (P u.1).eval u.2) (x₀,y₀))
    (root : (P x₀).eval y₀ = 0) (simple : (P x₀).derivative.eval y₀ ≠ 0) :
    ∃ φ : E → ℂ, AnalyticAt ℂ φ x₀ ∧ φ x₀ = y₀ ∧
      ∀ᶠ x in 𝓝 x₀, (P x).eval (φ x) = 0 := by
  let f (u : E × ℂ) := (P u.1).eval u.2
  have smooth : ContDiffAt ℂ ω f (x₀,y₀) := analytic.contDiffAt
  have ωpos : (ω : ℕ∞ω) ≠ 0 := by decide
  let c := (P x₀).derivative.eval y₀
  have vertical : (fderiv ℂ f (x₀,y₀)) ∘L ContinuousLinearMap.inr ℂ E ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ c := by
    have chain := (smooth.differentiableAt ωpos).hasFDerivAt.comp y₀
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) x₀ y₀)
    exact chain.unique ((P x₀).hasDerivAt y₀).hasFDerivAt
  have invertible : ((fderiv ℂ f (x₀,y₀)) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [vertical]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℂ c⁻¹)
    · apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_assoc]
      rw [inv_mul_cancel₀ simple, mul_one]
    · apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_assoc]
      rw [mul_inv_cancel₀ simple, mul_one]
  let φ := smooth.implicitFunction ωpos invertible
  exact ⟨φ, (smooth.contDiffAt_implicitFunction ωpos invertible).analyticAt,
    smooth.implicitFunction_apply_self ωpos invertible,
    (smooth.eventually_apply_implicitFunction ωpos invertible).mono fun _ eq => eq.trans root⟩

theorem rayOrbitPolynomial_graph_analytic {I : Type} [Fintype I] (P : MvPolynomial I K)
    (p : (I → ℂ) × ℂ) :
    AnalyticAt ℂ (fun u : (I → ℂ) × ℂ => MvPolynomial.eval₂ embed u.1 P) p := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.eval₂_C]
      exact analyticAt_const
  | add P Q hp hq =>
      simp only [MvPolynomial.eval₂_add]
      exact hp.add hq
  | mul_X P i hp =>
      have co : AnalyticAt ℂ (fun u : (I → ℂ) × ℂ => u.1 i) p :=
        ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt p.1).comp analyticAt_fst
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact hp.mul co

theorem rayPrimitivePolynomial_graph_analytic {I : Type} [Fintype I]
    (P : Polynomial (MvPolynomial I K)) (p : (I → ℂ) × ℂ) :
    AnalyticAt ℂ (fun u : (I → ℂ) × ℂ =>
      (P.map (MvPolynomial.eval₂Hom embed u.1)).eval u.2) p := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
      simp only [Polynomial.map_add, eval_add]
      exact hp.add hq
  | monomial n a =>
      have snd : AnalyticAt ℂ (fun u : (I → ℂ) × ℂ => u.2) p := analyticAt_snd
      simp only [Polynomial.map_monomial, eval_monomial, MvPolynomial.coe_eval₂Hom]
      exact (rayOrbitPolynomial_graph_analytic a p).mul (snd.pow n)

/-- At the selected point, the cleared primitive polynomial admits
an actual analytic root germ with the prescribed specialized value. -/
theorem rayPrimitivePolynomial_holomorphicBranch {I : Type} [Fintype I]
    (P : Polynomial (MvPolynomial I K)) (x₀ : I → ℂ) (y₀ : ℂ)
    (root : (P.map (MvPolynomial.eval₂Hom embed x₀)).eval y₀ = 0)
    (simple : (P.map (MvPolynomial.eval₂Hom embed x₀)).derivative.eval y₀ ≠ 0) :
    ∃ φ : (I → ℂ) → ℂ, AnalyticAt ℂ φ x₀ ∧ φ x₀ = y₀ ∧
      ∀ᶠ x in 𝓝 x₀, (P.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0 :=
  rayLocalBranch_of_parametricAnalytic (fun x => P.map (MvPolynomial.eval₂Hom embed x))
    x₀ y₀ (rayPrimitivePolynomial_graph_analytic P (x₀,y₀)) root simple

end ArticleI.Manuscript
