import ArticleOne.I4DescensoPrefixData
namespace I4Descenso
open NumberField Real Finset Filter
open PowerSeries (coeff)
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {I : Type} {P : MvPolynomial I ℤ}
  {Q C x w d : ℕ} {R : MP I} {Z A : PS}

def overhead (K : Type*) [Field K] [NumberField K] (C : ℕ) : ℝ :=
  2*(placePower K C:ℝ)+C+3

structure Packet (K : Type*) [Field K] [NumberField K] (Z A : PS)
    (x w d k : ℕ) (Λ : ℝ) : Prop where
  copy : Copies x w Z A
  width : 0 < w
  gap : w < x
  clear : ∀ n < x-w, ∃ z : ℤ, (z:ℚ) = d*coeff n Z
  pos : 0 < d
  one : 1 ≤ Λ
  size : log x ≤ Λ
  denom : log d ≤ Λ
  localBound : AllLocal K Z A (exp Λ) k

theorem Cleared.packet (K : Type*) [Field K] [NumberField K] (h : Cleared P Q C x w R Z A)
    (large : 2 ≤ Q) (logQ : 1 ≤ log Q) (wp : 0 < w) (dp : 0 < d) (cap : d ≤ Q^C)
    (clear : Through (Q^2) d (sizeZ P*Q^C) Z) :
    Packet K Z A x w d (placePower K C) (heightZ P + overhead K C*log Q) := by
  obtain ⟨space,sq⟩ := h.fit
  have hp : 0 ≤ heightZ P := log_nonneg (one_le_two.trans (le_max_left _ _))
  have lp : 0 ≤ log Q := by linarith
  have extra := mul_nonneg (Nat.cast_nonneg (α := ℝ) (placePower K C)) lp
  have cd := mul_nonneg (Nat.cast_nonneg (α := ℝ) C) lp
  refine ⟨h.copy,wp,by omega,?_,dp,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨z,eq,_⟩ := clear n (by omega)
    exact ⟨z,eq⟩
  · unfold overhead; nlinarith
  · have le : (x:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast (show x ≤ Q^2 by omega)
    have b := log_le_log (by exact_mod_cast (show 0 < x by omega)) le
    rw [log_pow] at b
    norm_num at b
    unfold overhead; nlinarith
  · have le : (d:ℝ) ≤ (Q:ℝ)^C := by exact_mod_cast cap
    have b := log_le_log (by positivity) le
    rw [log_pow] at b
    unfold overhead; nlinarith
  · have le : 2*(placePower K C:ℝ)+1 ≤ overhead K C := by unfold overhead; linarith
    have b := exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right le lp) (heightZ P))
    intro n
    obtain ⟨arch,finite⟩ := h.bounds.localCost K large n
    exact ⟨fun v => (arch v).trans (mul_le_mul_of_nonneg_right b (by positivity)),
      fun v => (finite v).trans (mul_le_mul_of_nonneg_right b (by positivity))⟩

theorem logLoss {η ε : ℝ} (ep : 0 < η) (pos : 0 < ε) (C : ℝ) :
    ∀ᶠ Q : ℕ in atTop, 2 ≤ Q ∧ 1 ≤ log Q ∧ 0 < widthAt η Q ∧ C*log Q ≤ ε*widthAt η Q := by
  let c := ε/(2*(|C|+1))
  have cp : 0 < c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ep).eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop ep).bound cp)]
    with Q large lq pow bound
  have lp : 0 ≤ log Q := by linarith
  rw [Real.norm_of_nonneg lp,Real.norm_of_nonneg (by linarith : 0 ≤ (Q:ℝ)^η)] at bound
  have floor : (Q:ℝ)^η < (widthAt η Q:ℝ)+1 := Nat.lt_floor_add_one _
  have wp : 0 < (widthAt η Q:ℝ) := by linarith
  refine ⟨large,lq,by exact_mod_cast wp,?_⟩
  unfold c at bound
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at bound
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) lp,
    mul_le_mul_of_nonneg_left (show (Q:ℝ)^η ≤ 2*widthAt η Q by linarith) pos.le]
end
end I4Descenso
