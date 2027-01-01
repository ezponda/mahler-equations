import ArticleOne.I4DescensoPacket
import Mathlib.Analysis.SpecificLimits.Normed
namespace I4Descenso
open Real Finset Filter
open PowerSeries (coeff)
noncomputable section
variable {E : Type*} [NormedField E] [CharZero E] {α : E} {k : ℕ} {B : ℝ}

def termAt (α : E) (Z : PS) (n : ℕ) : E := ((coeff n Z:ℚ):E)*α^n
def valueAt (α : E) (Z : PS) := ∑' n, termAt α Z n
def tailFactor (r : ℝ) (k : ℕ) := ∑' j : ℕ, (1+j:ℝ)^k*r^j

theorem polyGeom {r : ℝ} (rp : 0 < r) (lt : r < 1) (k : ℕ) :
    Summable fun j : ℕ => (1+j:ℝ)^k*r^j := by
  have sm := summable_pow_mul_geometric_of_norm_lt_one k (show ‖r‖ < 1 by
    rwa [Real.norm_of_nonneg rp.le])
  have t := ((summable_nat_add_iff 1).mpr sm).mul_right r⁻¹
  refine t.congr fun j => ?_
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  rw [add_comm (j:ℝ),mul_assoc,mul_assoc,mul_inv_cancel₀ rp.ne',mul_one]

def CoeffAt (E : Type*) [NormedField E] [CharZero E] (Z : PS) (B : ℝ) (k : ℕ) :=
  ∀ n : ℕ, ‖((coeff n Z:ℚ):E)‖ ≤ B*(1+n:ℝ)^k

theorem shiftBound {Z : PS} (h : CoeffAt E Z B k) (bp : 0 ≤ B)
    (rp : 0 < ‖α‖) (lt : ‖α‖ < 1) (l : ℕ) :
    Summable (fun j => ‖termAt α Z (l+j)‖) ∧
    ‖∑' j, termAt α Z (l+j)‖ ≤ B*(1+l:ℝ)^k*‖α‖^l*tailFactor ‖α‖ k := by
  let C := B*(1+l:ℝ)^k*‖α‖^l
  have sm := (polyGeom rp lt k).mul_left C
  have bound (j : ℕ) : ‖termAt α Z (l+j)‖ ≤ C*((1+j:ℝ)^k*‖α‖^j) := by
    rw [termAt,norm_mul,norm_pow,pow_add]
    have cap : 1+((l+j:ℕ):ℝ) ≤ (1+l:ℝ)*(1+j:ℝ) := by push_cast; nlinarith
    refine (mul_le_mul_of_nonneg_right ((h _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) cap k) bp)) (by positivity : 0 ≤ ‖α‖^l*‖α‖^j)).trans_eq ?_
    unfold C
    rw [mul_pow]
    ring
  have series := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound sm
  refine ⟨series,(norm_tsum_le_tsum_norm series).trans ?_⟩
  rw [tailFactor,← tsum_mul_left]
  exact series.tsum_le_tsum bound sm

theorem CoeffAt.summable [CompleteSpace E] {Z : PS} (h : CoeffAt E Z B k) (bp : 0 ≤ B)
    (rp : 0 < ‖α‖) (lt : ‖α‖ < 1) :
    Summable (fun j => ‖termAt α Z j‖) := by
  simpa only [zero_add] using (shiftBound h bp rp lt 0).1
end
end I4Descenso
