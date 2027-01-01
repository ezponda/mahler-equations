import Core.Lead180
import Mathlib.Analysis.SpecificLimits.Normed
namespace II180
open Real
variable {E V : Type} [Field E] [NormedField V] [IsUltrametricDist V]

private theorem growth (a : ℕ) (ha : 1 ≤ a) (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (a:ℝ)^⌈c * log (n+2)⌉₊ ≤ (a:ℝ) * (n+2:ℝ)^⌈c * log a⌉₊ := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ap : 0 < (a:ℝ) := by linarith
  have np : 1 ≤ (n+2:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul ap.ne' (by positivity),log_pow,log_pow]
  calc
    _ ≤ (c*log (n+2)+1)*log a := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg hc (log_nonneg np))).le (log_nonneg a1)
    _ = log a + (c*log a)*log (n+2) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.le_ceil _) (log_nonneg np)) _

theorem converges {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] V] (σ : E →+* V) (x : V) (hx : ‖x‖ < 1) (F : PowerSeries E)
    (a : ℕ) (ha : 1 ≤ a) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, IsIntegral ℤ ((a:E)^⌈c * Real.log (n+2)⌉₊ * PowerSeries.coeff n F)) :
    Summable (fun n : ℕ => ‖σ (PowerSeries.coeff n F) * x^n‖) := by
  by_cases z : x = 0
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [z,zero_pow hn]
  have hs := (summable_nat_add_iff 2).mpr
    (summable_norm_pow_mul_geometric_of_norm_lt_one ⌈c * log a⌉₊
      (show ‖‖x‖‖ < 1 by simpa using hx))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    ?_ ((hs.mul_right (‖x‖^2)⁻¹).mul_left (a:ℝ))
  intro n
  have bound := integralBound σ _ (h n)
  rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow] at bound
  let m := ⌈c * log (n+2)⌉₊
  have le : ‖σ (PowerSeries.coeff n F)‖ ≤ (a:ℝ)^m := by
    calc
      _ ≤ ((a:ℝ)*‖(a:V)‖)^m * ‖σ (PowerSeries.coeff n F)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (natLower (p:=p) V a ha))
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_of_le_one_right (by positivity) bound
  simp only [norm_mul,norm_pow,Real.norm_natCast,norm_norm,pow_add]
  rw [mul_assoc ((↑(n+2:ℕ):ℝ)^_),mul_assoc (‖x‖^n),mul_inv_cancel₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr z)),mul_one,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (le.trans (growth a ha c hc n)) (by positivity)
end II180
