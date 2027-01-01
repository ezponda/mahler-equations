import RayLaurentDilationSeries
import Exact.RegularCoefficients
import Exact.Denominators
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Localization.FractionRing

/-! The rational function field in the Laurent series field, and
compatibility of its Mahler substitution with Laurent dilation. -/
namespace ArticleI.Manuscript

open HahnSeries
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3200000

private noncomputable def rayLaurentPolynomial : K[X] →+* HahnSeries ℤ K :=
  (HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom

private theorem rayLaurentPolynomial_injective : Function.Injective rayLaurentPolynomial :=
  HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective K)

noncomputable def rayLaurentRationalField : FractionRing K[X] →+* HahnSeries ℤ K :=
  IsFractionRing.lift rayLaurentPolynomial_injective

noncomputable def rayRationalDilation (q : ℕ) (pos : 0 < q) :
    FractionRing K[X] →+* FractionRing K[X] :=
  IsFractionRing.lift
    (g := (algebraMap K[X] (FractionRing K[X])).comp (Polynomial.expand K q).toRingHom)
    ((IsFractionRing.injective K[X] (FractionRing K[X])).comp (Polynomial.expand_injective (R := K) pos))

theorem rayLaurentRationalField_dilation (q : ℕ) (large : 2 ≤ q) :
    rayLaurentRationalField.comp (rayRationalDilation q (by omega)) =
      (rayLaurentDilation K q large).comp rayLaurentRationalField := by
  apply IsLocalization.ringHom_ext (M := nonZeroDivisors K[X])
  apply RingHom.ext
  intro P
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  change rayLaurentRationalField (rayRationalDilation q _ (algebraMap K[X] (FractionRing K[X]) P)) = _
  rw [rayRationalDilation, IsFractionRing.lift_algebraMap]
  change rayLaurentRationalField (algebraMap K[X] (FractionRing K[X]) (Polynomial.expand K q P)) = _
  rw [rayLaurentRationalField, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
  change HahnSeries.ofPowerSeries ℤ K ((Polynomial.expand K q P : K[X]) : Series) = _
  rw [polyTranslate (show 0 < q by omega)]
  exact (rayLaurentDilation_powerSeries q large (P : Series)).symm

theorem rayLaurentRationalField_X :
    rayLaurentRationalField (algebraMap K[X] (FractionRing K[X]) Polynomial.X) =
      HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [rayLaurentRationalField, IsFractionRing.lift_algebraMap]
  change HahnSeries.ofPowerSeries ℤ K ((Polynomial.X : Polynomial K) : Series) = _
  rw [Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

theorem rayLaurentRationalField_constant :
    rayLaurentRationalField.comp ((algebraMap K[X] (FractionRing K[X])).comp Polynomial.C) =
      (HahnSeries.C : K →+* HahnSeries ℤ K) := by
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply, RingHom.comp_apply, rayLaurentRationalField, IsFractionRing.lift_algebraMap]
  change HahnSeries.ofPowerSeries ℤ K ((Polynomial.C a : K[X]) : Series) = _
  rw [Polynomial.coe_C, HahnSeries.ofPowerSeries_C]

theorem rayLaurentRationalField_of_rational (f : Series) (h : f ∈ rational) :
    ∃ r : FractionRing K[X], rayLaurentRationalField r = HahnSeries.ofPowerSeries ℤ K f := by
  obtain ⟨N,D,d0,eq⟩ := h
  have dn : D ≠ 0 := fun h => d0 (by rw [h, Polynomial.eval_zero])
  let e := algebraMap K[X] (FractionRing K[X])
  refine ⟨e N / e D, ?_⟩
  have dis : rayLaurentRationalField (e D) ≠ 0 :=
    (map_ne_zero rayLaurentRationalField).mpr ((map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr dn)
  rw [map_div₀, div_eq_iff dis]
  simp only [e, rayLaurentRationalField, IsFractionRing.lift_algebraMap]
  exact (congrArg (HahnSeries.ofPowerSeries ℤ K) eq).symm.trans (by simp [rayLaurentPolynomial, mul_comm])

theorem rayLaurentRationalField_to_rational (f : Series) (r : FractionRing K[X])
    (h : rayLaurentRationalField r = HahnSeries.ofPowerSeries ℤ K f) : f ∈ rational := by
  obtain ⟨N,D,d0, eq⟩ := IsFractionRing.div_surjective K[X] r
  let e := algebraMap K[X] (FractionRing K[X])
  have dn := mem_nonZeroDivisors_iff_ne_zero.mp d0
  have dis : rayLaurentRationalField (e D) ≠ 0 :=
    (map_ne_zero rayLaurentRationalField).mpr ((map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr dn)
  change e N / e D = r at eq
  rw [← eq, map_div₀, div_eq_iff dis] at h
  simp only [e, rayLaurentRationalField, IsFractionRing.lift_algebraMap] at h
  apply fractionRegular dn
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, mul_comm]
  exact h.symm

end ArticleI.Manuscript
