import Core.Return157
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace II159
open PowerSeries
variable {R : Type} [CommRing R]

def diff (j : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (n.choose j : R) * PowerSeries.coeff n f

theorem coeff_diff (j n : ℕ) (f : PowerSeries R) :
    coeff n (diff j f) = (n.choose j : R) * coeff n f := by simp [diff]

theorem diff_zero (f : PowerSeries R) : diff 0 f = f := by
  ext n
  simp [coeff_diff]

theorem diff_add (j : ℕ) (f g : PowerSeries R) :
    diff j (f + g) = diff j f + diff j g := by
  ext n
  simp [coeff_diff,mul_add]

theorem diff_sum {I : Type} (j : ℕ) (s : Finset I) (f : I → PowerSeries R) :
    diff j (∑ i ∈ s, f i) = ∑ i ∈ s, diff j (f i) := by
  ext n
  simp [coeff_diff,Finset.mul_sum]

theorem diff_mul (j : ℕ) (f g : PowerSeries R) :
    diff j (f*g) = ∑ a ∈ Finset.antidiagonal j, diff a.1 f * diff a.2 g := by
  ext n
  simp only [coeff_diff,coeff_mul,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm (s := Finset.antidiagonal j)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [← h,Nat.add_choose_eq,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul]
  ring

theorem diff_coe (j : ℕ) (p : Polynomial R) :
    ∃ q : Polynomial R, q.natDegree ≤ p.natDegree ∧
      diff j (p : PowerSeries R) = (q : PowerSeries R) := by
  refine ⟨trunc (p.natDegree + 1) (diff j (p : PowerSeries R)),
    Nat.le_of_lt_succ (natDegree_trunc_lt _ _), ?_⟩
  ext n
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · rw [coeff_diff,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

end II159
