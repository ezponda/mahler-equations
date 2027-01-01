import Core.World155
namespace II156
open MvPolynomial Real

theorem price (l B H : ℕ) [hp : Fact l.Prime] :
    ∃ P : II151.CostPoly, ∀ {m D M : ℕ} (ns : Fin m → ℕ), 0 < M →
      Real.log (((B+1)*(1+M*(H+1)^(Nat.log l M))*(Nat.log l M+2)*l^(2*(Nat.log l M+1)) : ℕ) : ℝ)
      ≤ II150.cost P ns D M := by
  let R : II151.CostPoly := X 1 * C (log (l : ℝ))⁻¹
  refine ⟨C (log (B+1 : ℝ)) + (C (log 2) + (X 1 + R * C (log (H+1 : ℝ)))) +
    (R + 1) + (2 * (R + 1)) * C (log (l : ℝ)), ?_⟩
  intro m D M ns hM
  have hl : (1 : ℝ) < l := by exact_mod_cast hp.out.one_lt
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hH : (1 : ℝ) ≤ H + 1 := by simp
  let n := Nat.log l M
  have hn : (n : ℝ) ≤ log M * (log l)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (log_pos hl), ← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self l hM.ne'
  have hu : (1 : ℝ) ≤ M * (H + 1 : ℝ)^n :=
    one_le_mul_of_one_le_of_one_le hM' (one_le_pow₀ hH)
  have he := log_le_log (show (0 : ℝ) < 1 + M * (H + 1 : ℝ)^n by positivity)
    (show 1 + M * (H + 1 : ℝ)^n ≤ 2 * (M * (H + 1 : ℝ)^n) by linarith)
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity), log_pow] at he
  have hf : log (n + 2 : ℝ) ≤ (n : ℝ) + 1 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < n + 2 by positivity)]
  simp [II150.cost, R]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  apply add_le_add
  · exact add_le_add (add_le_add le_rfl (he.trans (add_le_add le_rfl
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (log_nonneg hH)))))) (hf.trans (add_le_add hn le_rfl))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl)
      (by norm_num)) (log_pos hl).le

end II156
