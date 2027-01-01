import Core.Return154
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Algebraic.Basic
noncomputable section
namespace II155
open PowerSeries
variable {C : Type} [Field C]
def sectionQ (q a : ℕ) (y : PowerSeries C) := PowerSeries.mk (fun m => coeff (q*m+a) y)
theorem expansionSum (q : ℕ) (hq : 2 ≤ q) (y : PowerSeries C) :
    y = ∑ a ∈ Finset.range q, expand q (by omega) (sectionQ q a y) * X^a := by
  ext n
  rw [map_sum,Finset.sum_eq_single_of_mem (n % q) (Finset.mem_range.mpr (Nat.mod_lt n (by omega)))]
  · have e := Nat.div_add_mod n q
    have d : n - n % q = q*(n/q) := by omega
    rw [coeff_mul_X_pow',ite_eq_left (Nat.mod_le n q),coeff_expand,d,ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by omega),sectionQ,coeff_mk,e]
  intro a ha he
  rw [coeff_mul_X_pow']
  split
  · rename_i h
    rw [coeff_expand,ite_eq_right]
    intro hd
    apply he
    have lt := Finset.mem_range.mp ha
    conv => rhs; rw [← Nat.sub_add_cancel h,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt lt]
  · rfl
private theorem algAux (q : ℕ) (hq : 2 ≤ q) (D : Type) [Field D]
    [Algebra D (FractionRing (PowerSeries C))]
    (hf : ∀ y : PowerSeries C, ∃ d : D, algebraMap D (FractionRing (PowerSeries C)) d =
      algebraMap (PowerSeries C) _ (expand q (by omega) y))
    (x : FractionRing (PowerSeries C)) : IsAlgebraic D x := by
  let e := algebraMap (PowerSeries C) (FractionRing (PowerSeries C))
  have he (y : PowerSeries C) : IsIntegral D (e (expand q (by omega) y)) := by
    obtain ⟨d,hd⟩ := hf y
    rw [show e (expand q (by omega) y) = _ from hd.symm]
    exact isIntegral_algebraMap
  have hx : IsIntegral D (e X) := by
    apply IsIntegral.of_pow (show 0 < q by omega)
    rw [← map_pow,← expand_X q (by omega)]
    exact he _
  have all (y : PowerSeries C) : IsIntegral D (e y) := by
    rw [expansionSum q hq y,map_sum]
    apply IsIntegral.sum
    intro a _
    rw [map_mul,map_pow]
    exact (he _).mul (hx.pow a)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries C) x
  rw [div_eq_mul_inv]
  exact ((all a).mul (all b).inv).isAlgebraic

theorem alg (q : ℕ) (hq : 2 ≤ q)
    (f : FractionRing (PowerSeries C) →+* FractionRing (PowerSeries C))
    (hf : ∀ y, f (algebraMap (PowerSeries C) _ y) =
      algebraMap (PowerSeries C) _ (expand q (by omega) y))
    (x : FractionRing (PowerSeries C)) :
    ∃ p : Polynomial (FractionRing (PowerSeries C)), p ≠ 0 ∧ p.eval₂ f x = 0 := by
  exact @algAux C _ q hq (FractionRing (PowerSeries C)) _ f.toAlgebra
    (fun y => ⟨_,hf y⟩) x
end II155
