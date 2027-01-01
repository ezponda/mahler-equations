import ArticleOne.I4BaseThrough
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical
variable {κ b c : ℝ} {w m N : ℕ}

theorem nearDom (a : ℝ) (eq : a = exp (-κ))
    (small : 4*(1-a)⁻¹ ≤ exp ((κ-b-c)*m)) :
    exp (c*m) * a^(w+m)*(1-a)⁻¹ ≤ exp (-(b*m))*a^w/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_assoc _ (1-a)⁻¹,mul_comm (1-a)⁻¹]
  have pos : 0 < a := eq.symm ▸ exp_pos _
  apply le_trans (mul_le_mul_of_nonneg_left small (by positivity))
  rw [eq,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,Nat.cast_add]
  exact le_of_eq (congrArg exp (by ring))

theorem farDom (kp : 0 < κ) (bk : b ≤ κ/2) (mn : 16*(m:ℝ) ≤ N)
    (wn : w ≤ N/2) (a r : ℝ) (eq : a = exp (-κ)) (er : r = exp (-(3*κ/4)))
    (small : 4*(1-r)⁻¹ ≤ exp ((κ/8)*m)) :
    r^(N+1)*(1-r)⁻¹ ≤ exp (-(b*m))*a^w/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_assoc,mul_comm (1-r)⁻¹]
  have pos : 0 < r := er.symm ▸ exp_pos _
  apply le_trans (mul_le_mul_of_nonneg_left small (by positivity))
  rw [eq,er,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
  have wle : 2*(w:ℝ) ≤ N := by exact_mod_cast (show 2*w ≤ N by omega)
  nlinarith only [kp,mul_le_mul_of_nonneg_right bk (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left mn kp.le,mul_le_mul_of_nonneg_left wle kp.le,
    mul_nonneg kp.le (Nat.cast_nonneg (α := ℝ) m)]

theorem farPoint {α z : ℂ} (kp : 0 < κ) (ck : c ≤ κ/2) (mn : 16*(m:ℝ) ≤ N)
    (eq : ‖α‖ = exp (-κ)) {i : ℕ} (hi : N < i) (np : 0 < N)
    (h : ‖z‖ ≤ exp (c*m*i/N)) :
    ‖z*α^i‖ ≤ exp (-(3*κ/4))^i := by
  rw [norm_mul,norm_pow,eq]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  have l : c*m*i/N ≤ κ/4*i := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr np)]
    have t : c*m ≤ κ/4*N := by
      nlinarith only [mul_le_mul_of_nonneg_right ck (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_left mn kp.le,mul_nonneg kp.le (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) i)]
  linarith

theorem finalLoss (kp : 0 < κ) (bk : b ≤ κ/2) (mn : 16*(m:ℝ) ≤ N)
    (wn : w ≤ N/2) (np : 0 < N) (a : ℝ) (eq : a = exp (-κ)) :
    exp (-((κ+1)*N)) ≤ exp (-(b*m))*a^w/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have l : 2 ≤ exp (N:ℝ) := by linarith [Real.add_one_le_exp N,show (1:ℝ) ≤ N by exact_mod_cast np]
  apply (mul_le_mul_of_nonneg_left l (exp_pos _).le).trans
  rw [eq,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  have wle : 2*(w:ℝ) ≤ N := by exact_mod_cast (show 2*w ≤ N by omega)
  nlinarith only [mul_le_mul_of_nonneg_right bk (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left mn kp.le,mul_le_mul_of_nonneg_left wle kp.le,
    mul_nonneg kp.le (Nat.cast_nonneg (α := ℝ) m)]
end I4Base.First
