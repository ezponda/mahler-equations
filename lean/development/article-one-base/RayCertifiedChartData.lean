import RayCertifiedAnchorChart

/-! A chart object retains the nonzero polynomial, the primitive
root, the common denominator and their exact local identities. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

structure RayAnalyticMatrixChart {I S : Type} [Fintype I] (ξ : I → ℂ) (φ : (I → ℂ) → ℂ)
    (Ψ : (I → ℂ) → Matrix S S ℂ) where
  polynomial : Polynomial (MvPolynomial I K)
  denominator : MvPolynomial I K
  numerator : Matrix S S (Polynomial (MvPolynomial I K))
  nonzero : polynomial ≠ 0
  regular : eval₂ embed ξ denominator ≠ 0
  analytic : AnalyticAt ℂ φ ξ
  root : ∀ᶠ z in 𝓝 ξ, Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) polynomial = 0
  formula : ∀ᶠ z in 𝓝 ξ, Ψ z =
    (eval₂ embed z denominator)⁻¹ • numerator.map (Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z))

def RayAnalyticMatrixChart.congr {I S : Type} [Fintype I] {ξ : I → ℂ} {φ : (I → ℂ) → ℂ}
    {Ψ Ψ' : (I → ℂ) → Matrix S S ℂ} (chart : RayAnalyticMatrixChart ξ φ Ψ)
    (h : Ψ' =ᶠ[𝓝 ξ] Ψ) : RayAnalyticMatrixChart ξ φ Ψ' :=
  { chart with formula := (h.and chart.formula).mono fun _ hs => hs.1.trans hs.2 }

end ArticleI.Manuscript
