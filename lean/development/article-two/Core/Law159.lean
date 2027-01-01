import Core.Diff159
import Core.Chain159
import Core.Arg159
noncomputable section
namespace II159
open PowerSeries Finset
variable {R : Type} [CommRing R]
theorem diff_expand (h : ℕ) (hh : h ≠ 0) (j : ℕ) (f : PowerSeries R) :
    diff j (expand h hh f) =
    ∑ i ∈ range (j+1), C (bin h j i : R) * expand h hh (diff i f) := by
  ext n
  by_cases hn : h ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have e := congrArg (Int.castRingHom R) (chain h j m)
    simp only [map_sum,map_mul,Int.coe_castRingHom,Int.cast_natCast] at e
    simp only [coeff_diff,coeff_expand_mul,map_sum,coeff_C_mul,e,sum_mul,mul_assoc]
  simp only [coeff_diff,coeff_expand_of_not_dvd h hh _ hn,map_sum,coeff_C_mul,mul_zero,
    sum_const_zero]

theorem diff_scale (n j : ℕ) (f : PowerSeries R) :
    diff j ((n : PowerSeries R) * f) = (n : PowerSeries R) * diff j f := by
  ext m
  rw [← map_natCast (C : R →+* PowerSeries R),coeff_diff,coeff_C_mul,coeff_C_mul,coeff_diff]
  ring

def part (j : ℕ) (p : Polynomial R) := Classical.choose (diff_coe j p)
theorem part_spec (j : ℕ) (p : Polynomial R) :
    (part j p).natDegree ≤ p.natDegree ∧ diff j (p : PowerSeries R) = (part j p : PowerSeries R) :=
  Classical.choose_spec (diff_coe j p)

theorem expanded (n j h : ℕ) (hh : h ≠ 0) (p : Polynomial R) (f : PowerSeries R) :
    diff j ((n : PowerSeries R) * (p : PowerSeries R) * expand h hh f) =
    ∑ a ∈ antidiagonal j, ∑ i ∈ range (a.2+1),
      (n : PowerSeries R) * ((part a.1 p * Polynomial.C (bin h a.2 i : R) : Polynomial R) : PowerSeries R)
        * expand h hh (diff i f) := by
  rw [diff_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [diff_scale,(part_spec _ _).2,diff_expand,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [mul_assoc]
  rw [← map_intCast (Polynomial.coeToPowerSeries.ringHom (R:=R))]
  rfl
