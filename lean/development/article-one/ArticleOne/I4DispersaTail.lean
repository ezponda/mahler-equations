import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
def major (C r : ℝ) (k i : ℕ) := if k ≤ i then C*r^i else 0

theorem majorSum {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) (C : ℝ) (k : ℕ) :
    HasSum (major C r k) (C*r^k*(1-r)⁻¹) := by
  have zero : ∑ i ∈ range k, major C r k i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [major,not_le.mpr (mem_range.mp hi)]
  have h : HasSum (fun i => major C r k (i+k)) (C*r^k*(1-r)⁻¹) := by
    apply ((hasSum_geometric_of_lt_one hr lt).mul_left (C*r^k)).congr_fun
    intro i
    simp [major,pow_add]
    ring
  simpa only [zero,add_zero] using (hasSum_nat_add_iff k).mp h

theorem firstCoeff (z : ℕ → ℂ) (α Z : ℂ) (sum : HasSum (fun i => z i * α^i) Z)
    {w m N : ℕ} (isol : ∀ i < w+m, i ≠ w → z i = 0)
    {C r : ℝ} (hc : 0 ≤ C) (ha : ‖α‖ < 1) (hr : 0 ≤ r) (lt : r < 1)
    (near : ∀ i ≤ N, ‖z i‖ ≤ C)
    (far : ∀ i > N, ‖z i * α^i‖ ≤ r^i) :
    ‖z w‖ * ‖α‖^w - (C*‖α‖^(w+m)*(1-‖α‖)⁻¹ + r^(N+1)*(1-r)⁻¹) ≤ ‖Z‖ := by
  have h := (sum.sub (hasSum_ite_eq w (z w * α^w))).norm_le_of_bounded
    ((majorSum (norm_nonneg α) ha C (w+m)).add (majorSum hr lt 1 (N+1)))
  have est : ‖Z - z w * α^w‖ ≤ C*‖α‖^(w+m)*(1-‖α‖)⁻¹ + 1*r^(N+1)*(1-r)⁻¹ := by
    apply h
    intro i
    have nn (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : 0 ≤ major a b k i := by
      unfold major
      split <;> positivity
    have h1 := nn C ‖α‖ hc (norm_nonneg _) (w+m)
    have h2 := nn 1 r zero_le_one hr (N+1)

    by_cases e : i = w
    · subst i
      simpa using add_nonneg h1 h2
    rw [if_neg e,sub_zero]
    by_cases hi : i ≤ N
    · by_cases lo : w+m ≤ i
      · apply le_add_of_le_of_nonneg _ h2
        rw [norm_mul,norm_pow,major,if_pos lo]
        exact mul_le_mul_of_nonneg_right (near i hi) (by positivity)
      · rw [isol i (lt_of_not_ge lo) e,zero_mul,norm_zero]
        exact add_nonneg h1 h2
    · apply le_add_of_nonneg_of_le h1
      rw [major,if_pos (show N+1 ≤ i by omega),one_mul]
      exact far i (by omega)
  rw [one_mul,norm_sub_rev] at est
  have hle := (norm_sub_norm_le (z w * α^w) Z).trans est
  rw [norm_mul,norm_pow] at hle
  linarith
end I4Dispersa
