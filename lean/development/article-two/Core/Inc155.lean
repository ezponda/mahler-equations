import Core.Return154
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
noncomputable section
namespace II155
variable (C : Type) [Field C]
def ps : PowerSeries C →+* AlgebraicClosure (FractionRing (PowerSeries C)) :=
  (algebraMap (FractionRing (PowerSeries C)) (AlgebraicClosure (FractionRing (PowerSeries C)))).comp
    (algebraMap (PowerSeries C) (FractionRing (PowerSeries C)))
theorem ps_injective : Function.Injective (ps C) :=
  (algebraMap (FractionRing (PowerSeries C)) (AlgebraicClosure (FractionRing (PowerSeries C)))).injective.comp
    (IsFractionRing.injective _ _)
theorem intoSeries : Function.Injective ((ps C).comp Polynomial.coeToPowerSeries.ringHom) :=
  (ps_injective C).comp (Polynomial.coe_injective C)
def rf : RatFunc C →+* AlgebraicClosure (FractionRing (PowerSeries C)) :=
  IsFractionRing.lift (intoSeries C)
def inc : AlgebraicClosure (RatFunc C) →+* AlgebraicClosure (FractionRing (PowerSeries C)) :=
  letI : Algebra (RatFunc C) (AlgebraicClosure (FractionRing (PowerSeries C))) := (rf C).toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure (RatFunc C) →ₐ[RatFunc C]
    AlgebraicClosure (FractionRing (PowerSeries C))).toRingHom
theorem inc_base (f : RatFunc C) :
    inc C (algebraMap (RatFunc C) (AlgebraicClosure (RatFunc C)) f) = rf C f := by
  let : Algebra (RatFunc C) (AlgebraicClosure (FractionRing (PowerSeries C))) := (rf C).toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure (RatFunc C) →ₐ[RatFunc C]
    AlgebraicClosure (FractionRing (PowerSeries C))).commutes f
theorem inc_poly (f : Polynomial C) :
    inc C (algebraMap (RatFunc C) (AlgebraicClosure (RatFunc C)) (algebraMap (Polynomial C) (RatFunc C) f)) =
    ps C (f : PowerSeries C) := by
  rw [inc_base,rf,IsFractionRing.lift_algebraMap]
  rfl
theorem inc_X :
    inc C (algebraMap (RatFunc C) (AlgebraicClosure (RatFunc C)) RatFunc.X) =
    ps C PowerSeries.X := by
  simpa only [RatFunc.algebraMap_X,Polynomial.coe_X] using inc_poly C Polynomial.X
theorem inc_C (a : C) :
    inc C (algebraMap (RatFunc C) (AlgebraicClosure (RatFunc C)) (RatFunc.C a)) =
    ps C (PowerSeries.C a) := by
  simpa only [RatFunc.algebraMap_C,Polynomial.coe_C] using inc_poly C (Polynomial.C a)
