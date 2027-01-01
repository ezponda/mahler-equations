import RayAnalyticGermField
import RayAnalyticOrbitCompatibility

/-! A transported polynomial root is algebraic over the actual
rational-function field of the orbit variables. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

noncomputable def rayGermAtPoint {X : Type} [TopologicalSpace X] (ξ : X) :
    Germ (𝓝 ξ) ℂ →+* ℂ where
  toFun g := g.liftOn (fun f => f ξ) (fun _ _ h => h.self_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl

noncomputable def rayAnalyticGermAtPoint {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (ξ : X) :
    rayAnalyticGermRing ξ →+* ℂ :=
  (rayGermAtPoint ξ).comp (rayAnalyticGermRing ξ).subtype

theorem rayGermPolynomialRingHom_apply {I : Type} [Fintype I] (ξ : I → ℂ) (P : MvPolynomial I K) :
    ((rayGermPolynomialRingHom ξ P : rayAnalyticGermRing ξ) : Germ (𝓝 ξ) ℂ) =
      Germ.ofFun (fun z => eval₂ embed z P) := rfl

theorem rayGermFunctionField_base {I : Type} [Fintype I] (ξ : I → ℂ) (P : MvPolynomial I K) :
    rayGermFunctionField ξ (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) P) =
      algebraMap (rayAnalyticGermRing ξ) (FractionRing (rayAnalyticGermRing ξ)) (rayGermPolynomialRingHom ξ P) :=
  IsLocalization.lift_eq _ P

private noncomputable def rayPointwiseALEval {I : Type} [Fintype I]
    (ξ : I → ℂ) (f : (I → ℂ) → ℂ) : Polynomial (MvPolynomial I K) →+* Germ (𝓝 ξ) ℂ :=
  (Germ.coeRingHom (𝓝 ξ)).comp
    { toFun := fun P z => Polynomial.eval₂RingHom (eval₂Hom embed z) (f z) P
      map_zero' := by funext z; simp
      map_one' := by funext z; simp
      map_add' := by intro P Q; funext z; exact map_add (Polynomial.eval₂RingHom _ _) P Q
      map_mul' := by intro P Q; funext z; exact map_mul (Polynomial.eval₂RingHom _ _) P Q }

theorem rayAnalyticRoot_isAlgebraic {I : Type} [Fintype I] (ξ : I → ℂ)
    (P : Polynomial (MvPolynomial I K)) (nonzero : P ≠ 0)
    (φ : (I → ℂ) → ℂ) (analytic : AnalyticAt ℂ φ ξ)
    (root : ∀ᶠ z in 𝓝 ξ, Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) P = 0) :
    let F := FractionRing (MvPolynomial I K)
    let L := FractionRing (rayAnalyticGermRing ξ)
    letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
    IsAlgebraic F (algebraMap (rayAnalyticGermRing ξ) L (rayAnalyticGermOf ξ φ analytic)) := by
  let F := FractionRing (MvPolynomial I K)
  let G := rayAnalyticGermRing ξ
  let L := FractionRing G
  let e := rayGermFunctionField ξ
  letI : Algebra F L := e.toAlgebra
  let g : G := rayAnalyticGermOf ξ φ analytic
  let r := rayGermPolynomialRingHom ξ
  let a := algebraMap G L
  let i := algebraMap (MvPolynomial I K) F
  have pointwise : G.subtype.comp (Polynomial.eval₂RingHom r g) = rayPointwiseALEval ξ φ := by
    apply Polynomial.ringHom_ext
    · intro Q
      change ((Polynomial.eval₂ r g (Polynomial.C Q) : G) : Germ (𝓝 ξ) ℂ) =
        Germ.ofFun (fun z => Polynomial.eval₂ (eval₂Hom embed z) (φ z) (Polynomial.C Q))
      rw [Polynomial.eval₂_C]
      exact (rayGermPolynomialRingHom_apply ξ Q).trans
        (congrArg Germ.ofFun (funext fun z => by rw [Polynomial.eval₂_C]; rfl))
    · change ((Polynomial.eval₂ r g Polynomial.X : G) : Germ (𝓝 ξ) ℂ) =
        Germ.ofFun (fun z => Polynomial.eval₂ (eval₂Hom embed z) (φ z) Polynomial.X)
      rw [Polynomial.eval₂_X]
      exact congrArg Germ.ofFun (funext fun z => (Polynomial.eval₂_X _ _).symm)
  have zero : Polynomial.eval₂RingHom r g P = 0 := by
    apply Subtype.val_injective
    change (G.subtype.comp (Polynomial.eval₂RingHom r g)) P = _
    rw [pointwise]
    exact Germ.coe_eq.mpr root
  have comp : e.comp i = a.comp r := by
    apply RingHom.ext
    intro Q
    exact rayGermFunctionField_base ξ Q
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr nonzero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  change Polynomial.eval₂ (e.comp i) (a g) P = 0
  rw [comp, ← Polynomial.hom_eval₂]
  change a (Polynomial.eval₂RingHom r g P) = _
  rw [zero, map_zero]

end ArticleI.Manuscript
