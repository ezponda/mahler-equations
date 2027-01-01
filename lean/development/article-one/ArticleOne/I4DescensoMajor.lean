import ArticleOne.I4DescensoCommon
namespace I4Descenso
open NumberField Real Finset
open PowerSeries (coeff)
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {Z A : PS} {x w d k : ℕ} {Λ : ℝ}

def tailExponent (k : ℕ) (T : ℝ) := 3*k+T+6

theorem PrefixWindow.major (h : PrefixWindow Z A x w d k Λ) {T r : ℝ}
    (tp : 0 ≤ T) (cap : tailFactor r k ≤ T) (rp : 0 ≤ r) :
    tailCost x w k Λ r ≤ exp (tailExponent k T*Λ) ∧
    d*(tailCost x w k Λ r + tailCost x w k Λ r) ≤ exp (tailExponent k T*Λ) := by
  have one := h.one
  have lp : 0 ≤ Λ := by linarith
  have two : 2 ≤ exp Λ := by linarith [add_one_le_exp Λ]
  have dp : (d:ℝ) ≤ exp Λ := (log_le_iff_le_exp (by exact_mod_cast h.pos)).mp h.denom
  have pos := h.width
  have gap := h.gap
  have xp : (x:ℝ) ≤ exp Λ := (log_le_iff_le_exp (by exact_mod_cast (show 0 < x by omega))).mp h.size
  have wp : (w:ℝ) ≤ x := by exact_mod_cast gap.le
  have len : 1+(x:ℝ)+w ≤ exp (3*Λ) := by
    rw [show 3*Λ = Λ+Λ+Λ by ring,exp_add,exp_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 3 ≤ exp Λ*exp Λ by nlinarith) (exp_pos Λ).le]
  have p := pow_le_pow_left₀ (by positivity) len k
  have q := pow_le_pow_left₀ (by positivity) (show (1:ℝ)+w ≤ exp (3*Λ) by linarith) k
  have t : T ≤ exp (T*Λ) := by nlinarith [add_one_le_exp (T*Λ)]
  have sum : (1+(x:ℝ)+w)^k+(1+w:ℝ)^k ≤ exp (Λ+(k:ℝ)*(3*Λ)) := by
    rw [exp_add,exp_nat_mul]
    exact (add_le_add p q).trans (by rw [← two_mul]; gcongr)
  let a := Λ+(Λ+(k:ℝ)*(3*Λ))+T*Λ
  have b : exp Λ*((1+(x:ℝ)+w)^k+(1+w:ℝ)^k)*tailFactor r k ≤ exp a := by
    unfold a
    rw [exp_add,exp_add Λ (Λ+_)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left sum (exp_pos _).le) (cap.trans t)
      (tsum_nonneg fun _ => by positivity) (by positivity)
  have cost : tailCost x w k Λ r ≤ exp (Λ+a) := by
    have low : 1 ≤ exp a := one_le_exp_iff.mpr (by unfold a; positivity)
    rw [exp_add]
    unfold tailCost
    exact (add_le_add low b).trans (by rw [← two_mul]; gcongr)
  constructor
  · exact cost.trans (exp_le_exp.mpr (by unfold a tailExponent; nlinarith))
  · rw [← two_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg d)).trans ?_
    refine (mul_le_mul dp (mul_le_mul_of_nonneg_right two (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold a tailExponent
    nlinarith
theorem Packet.major (h : Packet K Z A x w d k Λ) {T r : ℝ}
    (tp : 0 ≤ T) (cap : tailFactor r k ≤ T) (rp : 0 ≤ r) :
    tailCost x w k Λ r ≤ exp (tailExponent k T*Λ) ∧
    d*(tailCost x w k Λ r + tailCost x w k Λ r) ≤ exp (tailExponent k T*Λ) :=
  h.window.major tp cap rp

end
end I4Descenso
