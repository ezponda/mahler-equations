import RayAlgebraicChart
import RayActualNormalizedTransport

/-! Regular rational orbit coefficients map to algebraic analytic
germs without choosing a primitive branch. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

noncomputable def rayOrbitAlgebraicGerms {I : Type} [Fintype I] (q s : I → ℕ) (α : K) :
    RayOrbitRing q α →+* rayAlgebraicAnalyticRing (rayBlockOrbitPoint q α s) := by
  let ξ := rayBlockOrbitPoint q α s
  let f := (rayGermPolynomialRingHom ξ).codRestrict (rayAlgebraicAnalyticRing ξ)
    (rayGermPolynomialRingHom_algebraic ξ)
  refine IsLocalization.lift (M := orbitDenominators embed (rayBlockOrbitPoint q α)) (g := f) fun D => ?_
  apply rayAlgebraicAnalyticRing_unit ξ
  change eval₂ embed ξ D.val ≠ 0
  exact D.property s

noncomputable def rayAlgebraicGermEmbedding {I : Type} [Fintype I] (ξ : I → ℂ) :
    rayAlgebraicAnalyticRing ξ →+* Germ (𝓝 ξ) ℂ :=
  (rayAnalyticGermRing ξ).subtype.comp (rayAlgebraicAnalyticRing ξ).subtype

theorem rayOrbitAlgebraicGerms_compare {I : Type} [Fintype I] (q s : I → ℕ) (α : K)
    (φ : (I → ℂ) → ℂ)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0) :
    (rayAlgebraicGermEmbedding (rayBlockOrbitPoint q α s)).comp (rayOrbitAlgebraicGerms q s α) =
      rayOrbitAnalyticCoefficients q s α φ := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro P
  let ξ := rayBlockOrbitPoint q α s
  let f := (rayGermPolynomialRingHom ξ).codRestrict (rayAlgebraicAnalyticRing ξ)
    (rayGermPolynomialRingHom_algebraic ξ)
  have read : rayOrbitAlgebraicGerms q s α
      (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P) = f P := IsLocalization.lift_eq _ P
  change rayAlgebraicGermEmbedding ξ (rayOrbitAlgebraicGerms q s α
      (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P)) = _
  rw [read, RingHom.comp_apply, rayOrbitAnalyticCoefficients_polynomial q s α φ separates]
  rfl

theorem rayOrbitAlgebraicGerms_block {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K) (rhs : ∀ i j, AllowedRHS (R i j))
    (B : ∀ i, Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
    (r : ∀ i, ℕ → J i → K)
    (values : ∀ i t j, HasSum (term (R i j) (embed (α^(q i^t)))) (embed (r i t j)))
    (numeric : ∀ i s, (B i).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix (A i) (r i (s i))).map embed)
    (s d : I → ℕ) :
    let ξ := rayBlockOrbitPoint q α s
    let M i := rayRegularOrbitIterate q α i (B i)
    let T := (rayRegularBlockMatrix M d).map (rayOrbitAlgebraicGerms q s α)
    T.map (rayAlgebraicGermEmbedding ξ) = fun u v =>
      Germ.ofFun (fun z => rayAnalyticBlockMatrix q R A z d u v) := by
  dsimp only
  rw [Matrix.map_map]
  change (rayRegularBlockMatrix _ d).map
    ((rayAlgebraicGermEmbedding (rayBlockOrbitPoint q α s)).comp (rayOrbitAlgebraicGerms q s α)) = _
  rw [rayOrbitAlgebraicGerms_compare q s α 0 separates]
  exact rayOrbitAnalyticCoefficients_block q hq α inside separates R A rhs B r values numeric s d 0

end ArticleI.Manuscript
