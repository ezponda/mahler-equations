import ArticleOne.I4BaseJetValues
import Mathlib.RingTheory.PowerSeries.Derivative
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript ArticleI.R1 Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {f : Series}
local instance : Algebra RationalField LaurentField := rayLaurentRationalField.toAlgebra

def ordinarySeries (N : S → ℕ) (f : Series) (i : Grid N × Fin m) :=
  PowerSeries.derivative^[i.2.val] (shifts N f i.1)

theorem weightedOrdinary (i : Grid N × Fin m) :
    fullW N f m i = PowerSeries.X ^ i.2.val * ordinarySeries N f i := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [fullW,weighted,LinearMap.coe_mk,AddHom.coe_mk,PowerSeries.coeff_mk,
    mix,min_eq_right i.2.isLt.le,Nat.sub_eq_zero_of_le i.2.isLt.le,pow_zero,mul_one,falling_eq]
  by_cases h : i.2.val ≤ n
  · rw [ite_eq_left h,ordinarySeries,PowerSeries.coeff_iterate_derivative,
      ← Nat.add_descFactorial_eq_ascFactorial,Nat.sub_add_cancel h]
  · rw [ite_eq_right h,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul]

def formalPoint (g : Series) := HahnSeries.ofPowerSeries ℤ K g

def invPower (j : ℕ) : RationalField :=
  (algebraMap (Polynomial K) RationalField (Polynomial.X ^ j))⁻¹

theorem invPowerNe (j : ℕ) : invPower j ≠ 0 :=
  inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) RationalField)).mpr
    (pow_ne_zero _ Polynomial.X_ne_zero))

theorem ordinaryScale (i : Grid N × Fin m) :
    formalPoint (ordinarySeries N f i) =
      algebraMap RationalField LaurentField (invPower i.2.val) * formalPoint (fullW N f m i) := by
  have b (p : Polynomial K) :
      algebraMap RationalField LaurentField (algebraMap (Polynomial K) RationalField p) =
        formalPoint (p : Series) := by
    change rayLaurentRationalField (algebraMap (Polynomial K) RationalField p) = _
    rw [rayLaurentRationalField,IsFractionRing.lift_algebraMap]
    rfl
  rw [invPower,map_inv₀,b,weightedOrdinary,Polynomial.coe_pow,Polynomial.coe_X]
  unfold formalPoint
  rw [map_mul,inv_mul_cancel_left₀]
  exact (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr
    (pow_ne_zero _ PowerSeries.X_ne_zero)

theorem boxJetFunctions (hs : PrimeSet S) (sn : S.Nonempty)
    (hf : PascalOn (S := S) univ f) (N : S → ℕ) (m : ℕ) :
    R1.functionalDegree (ordinarySeries (m := m) N f) = (boxSize N m : Cardinal) ∧
    AlgebraicIndependent RationalField
      (fun i : Rim N × Fin m => formalPoint (ordinarySeries N f (includeRim i))) := by
  obtain ⟨rank,ai⟩ := functionalJets hs sn hf N m m
  constructor
  · change Algebra.trdeg RationalField (IntermediateField.adjoin RationalField
      (Set.range (fun i : Grid N × Fin m => formalPoint (ordinarySeries N f i)))) = _
    rw [scaleField (fun i : Grid N × Fin m => invPower i.2.val)
      (fun _ => invPowerNe _) (ordinaryScale (f := f))]
    exact rank
  · exact scaleIndependent (fun i : Rim N × Fin m => invPower i.2.val)
      (fun _ => invPowerNe _) (fun i => ordinaryScale (f := f) (includeRim i))
      (independentOverRationalField ai)
end I4Base
