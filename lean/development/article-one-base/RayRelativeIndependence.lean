import RaySeparateAlgebraicGerms
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Independent coordinate variables may be put into the rational
coefficient field and then into its algebraic closure inside the germ
field. -/
namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 3600000

theorem rayRelativeIndependence {K E I J F : Type} [Field K] [Field E] [Algebra K E]
    [Field F] [Algebra (MvPolynomial I K) F] [IsFractionRing (MvPolynomial I K) F] [Algebra F E]
    (x : I → E) (y : J → E)
    (evaluation : ∀ P : MvPolynomial I K,
      algebraMap F E (algebraMap (MvPolynomial I K) F P) = aeval x P)
    (joint : AlgebraicIndependent K (Sum.elim y x)) : AlgebraicIndependent F y := by
  let R := MvPolynomial I K
  let e := sumAlgEquiv K J I
  let j : R →ₐ[K] E := aeval x
  letI : Algebra R E := j.toRingHom.toAlgebra
  have relative : AlgebraicIndependent R y := by
    change Function.Injective (aeval y : MvPolynomial J R →ₐ[R] E)
    let v := (aeval y : MvPolynomial J R →ₐ[R] E).toRingHom
    have compatibility : v.comp e.toRingHom = (aeval (Sum.elim y x)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change (aeval y : MvPolynomial J R →ₐ[R] E) (sumAlgEquiv K J I (C a)) =
          aeval (Sum.elim y x) (C a)
        rw [sumAlgEquiv_C_inl, aeval_C, aeval_C]
        exact aeval_C x a
      · intro s
        change (aeval y : MvPolynomial J R →ₐ[R] E) (sumAlgEquiv K J I (X s)) =
          aeval (Sum.elim y x) (X s)
        cases s with
        | inl t => rw [sumAlgEquiv_X_inl, aeval_X, aeval_X]; rfl
        | inr i =>
          rw [sumAlgEquiv_X_inr, aeval_C, aeval_X]
          exact aeval_X x i
    have injective : Function.Injective (v ∘ e.toRingHom) := by
      change Function.Injective (v.comp e.toRingHom)
      rw [compatibility]
      exact joint
    exact injective.of_comp_right e.surjective
  haveI : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq (fun p => (evaluation p).symm)
  haveI : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  exact relative.extendScalars F

end ArticleI.Manuscript
