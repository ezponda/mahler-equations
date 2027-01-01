import RayLaurentRationalField
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Independence over the one-variable rational function field implies
independence over K after adjoining the actual series X to the list. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 4400000

theorem rayLaurentAugmentation {U : Type} (x : U → Series) :
    let F := FractionRing K[X]
    letI : Algebra F (HahnSeries ℤ K) := rayLaurentRationalField.toAlgebra
    AlgebraicIndependent F (fun i => HahnSeries.ofPowerSeries ℤ K (x i)) →
      AlgebraicIndependent K (fun j : Option U => j.elim PowerSeries.X x) := by
  dsimp only
  intro ind
  let F := FractionRing K[X]
  let H := HahnSeries ℤ K
  letI : Algebra F H := rayLaurentRationalField.toAlgebra
  let τ := HahnSeries.ofPowerSeries ℤ K
  let L : MvPolynomial (Option U) K ≃ₐ[K] MvPolynomial (U ⊕ PUnit.{1}) K :=
    renameEquiv K (Equiv.optionEquivSumPUnit.{0,0} U)
  let C₀ := sumAlgEquiv K U PUnit.{1}
  let uni := MvPolynomial.uniqueAlgEquiv K PUnit.{1}
  let j := (algebraMap K[X] F).comp uni.toRingHom
  have jInj : Function.Injective j := (IsFractionRing.injective K[X] F).comp uni.injective
  let ext := MvPolynomial.map (σ := U) j
  let ev := aeval (R := F) (fun i => τ (x i))
  let orig := aeval (R := K) (fun j : Option U => j.elim PowerSeries.X x)
  have exactCoeffs : τ.comp orig.toRingHom = ((ev.toRingHom.comp ext).comp C₀.toRingHom).comp L.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change τ (orig (C a)) = ev (ext (sumAlgEquiv K U PUnit.{1} (rename (Equiv.optionEquivSumPUnit.{0,0} U) (C a))))
      rw [aeval_C, rename_C]
      change τ (PowerSeries.C a) = ev (ext (sumAlgEquiv K U PUnit.{1} (C a)))
      rw [sumAlgEquiv_C_inl]
      change τ (PowerSeries.C a) = ev (MvPolynomial.map j (C (C a)))
      rw [MvPolynomial.map_C, aeval_C]
      have eq := DFunLike.congr_fun rayLaurentRationalField_constant a
      change τ (PowerSeries.C a) = rayLaurentRationalField (j (C a))
      exact (HahnSeries.ofPowerSeries_C a).trans (by simpa [j, uni] using eq.symm)
    · intro u
      change τ (orig (X u)) = ev (ext (sumAlgEquiv K U PUnit.{1} (rename (Equiv.optionEquivSumPUnit.{0,0} U) (X u))))
      rw [aeval_X, rename_X]
      cases u with
      | none =>
        rw [Equiv.optionEquivSumPUnit_none, sumAlgEquiv_X_inr]
        change τ PowerSeries.X = ev (MvPolynomial.map j (C (X PUnit.unit.{1})))
        rw [MvPolynomial.map_C, aeval_C]
        change τ PowerSeries.X = rayLaurentRationalField (algebraMap K[X] F (uni (X PUnit.unit.{1})))
        rw [show uni (X PUnit.unit.{1}) = Polynomial.X by
            change eval₂ Polynomial.C (fun _ : PUnit.{1} => Polynomial.X) (X PUnit.unit.{1}) = _
            rw [eval₂_X],
          show τ PowerSeries.X = HahnSeries.single (1 : ℤ) (1 : K) from HahnSeries.ofPowerSeries_X,
          rayLaurentRationalField_X]
      | some u =>
        rw [Equiv.optionEquivSumPUnit_some, sumAlgEquiv_X_inl]
        change τ (x u) = ev (MvPolynomial.map j (X u))
        rw [MvPolynomial.map_X, aeval_X]
  have inj : Function.Injective (τ.comp orig.toRingHom) := by
    rw [exactCoeffs]
    exact (show Function.Injective ev from ind).comp
      ((MvPolynomial.map_injective _ jInj).comp (C₀.injective.comp L.injective))
  intro P Q eq
  exact inj (congrArg τ eq)

end ArticleI.Manuscript
