import RayAlgebraicGermRoot

/-! Regular algebraic germs form a coefficient ring with a defined
specialization at the prescribed point. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

noncomputable def rayAlgebraicAnalyticRing {I : Type} [Fintype I] (ξ : I → ℂ) :
    Subring (rayAnalyticGermRing ξ) :=
  let F := FractionRing (MvPolynomial I K)
  let L := FractionRing (rayAnalyticGermRing ξ)
  letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
  (algebraicClosure F L).toSubring.comap (algebraMap (rayAnalyticGermRing ξ) L)

theorem rayAlgebraicAnalyticRing_mem {I : Type} [Fintype I] (ξ : I → ℂ) (z : rayAnalyticGermRing ξ) :
    let F := FractionRing (MvPolynomial I K)
    let L := FractionRing (rayAnalyticGermRing ξ)
    letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
    z ∈ rayAlgebraicAnalyticRing ξ ↔ IsAlgebraic F (algebraMap (rayAnalyticGermRing ξ) L z) :=
  by
    letI : Algebra (FractionRing (MvPolynomial I K)) (FractionRing (rayAnalyticGermRing ξ)) :=
      (rayGermFunctionField ξ).toAlgebra
    exact mem_algebraicClosure_iff

theorem rayGermPolynomialRingHom_algebraic {I : Type} [Fintype I] (ξ : I → ℂ)
    (P : MvPolynomial I K) : rayGermPolynomialRingHom ξ P ∈ rayAlgebraicAnalyticRing ξ := by
  apply (rayAlgebraicAnalyticRing_mem ξ _).2
  rw [← rayGermFunctionField_base]
  let F := FractionRing (MvPolynomial I K)
  let L := FractionRing (rayAnalyticGermRing ξ)
  letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
  exact isAlgebraic_algebraMap (R := F) (A := L) (algebraMap (MvPolynomial I K) F P)

theorem rayGermPrimitiveRoot_algebraic {I : Type} [Fintype I] (ξ : I → ℂ)
    (P : Polynomial (MvPolynomial I K)) (nonzero : P ≠ 0)
    (φ : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ φ ξ)
    (root : ∀ᶠ z in 𝓝 ξ, Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) P = 0) :
    rayAnalyticGermOf ξ φ analytic ∈ rayAlgebraicAnalyticRing ξ :=
  (rayAlgebraicAnalyticRing_mem ξ _).2 (rayAnalyticRoot_isAlgebraic ξ P nonzero φ analytic root)

theorem rayAlgebraicAnalyticRing_inv {I : Type} [Fintype I] (ξ : I → ℂ)
    (f : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ f ξ) (nonzero : f ξ ≠ 0)
    (mem : rayAnalyticGermOf ξ f analytic ∈ rayAlgebraicAnalyticRing ξ) :
    rayAnalyticGermOf ξ (fun z => (f z)⁻¹) (analytic.inv nonzero) ∈ rayAlgebraicAnalyticRing ξ := by
  let G := rayAnalyticGermRing ξ
  let F := FractionRing (MvPolynomial I K)
  let L := FractionRing G
  letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
  let e := algebraMap G L
  let u := rayAnalyticGermOf ξ f analytic
  let v := rayAnalyticGermOf ξ (fun z => (f z)⁻¹) (analytic.inv nonzero)
  have cancels : u*v = 1 := by
    apply Subtype.ext
    change Germ.ofFun f * Germ.ofFun (fun z => (f z)⁻¹) = Germ.ofFun (1 : (I → ℂ) → ℂ)
    rw [← Germ.coe_mul, Germ.coe_eq]
    exact (analytic.continuousAt.eventually_ne nonzero).mono fun z hz => mul_inv_cancel₀ hz
  have product : e u * e v = 1 := by rw [← map_mul, cancels, map_one]
  have inverse : e v = (e u)⁻¹ := eq_inv_of_mul_eq_one_right product
  apply (rayAlgebraicAnalyticRing_mem ξ _).2
  change IsAlgebraic F (e v)
  rw [inverse]
  exact ((rayAlgebraicAnalyticRing_mem ξ u).1 mem).inv

end ArticleI.Manuscript
