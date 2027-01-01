import Core.Transfer
noncomputable section
namespace II108
open II105 II106 II107 PowerSeries Filter Finset
variable {E : Type} [Field E] [NumberField E]
def controlled (a c : ℕ) (f : PowerSeries E) :=
  ∀ T : ℕ, ∀ n ≤ T, (∀ τ : E →+* ℂ, ‖τ (coeff n f)‖ ≤ (T+2:ℝ)^c) ∧
    IsIntegral ℤ ((a:E)^⌈((c:ℝ)+1) * Real.log (T+2)⌉₊ * coeff n f)
variable {a c : ℕ} {f : PowerSeries E}
theorem controlled.expandBy (hf : controlled a c f) (d : ℕ) (hd : d ≠ 0) :
    controlled a c (expand d hd f) := by
  intro T n hn
  rw [coeff_expand]
  split
  · exact hf _ _ ((Nat.div_le_self _ _).trans hn)
  · simp only [map_zero,norm_zero,mul_zero]
    exact ⟨fun _ => by positivity,isIntegral_zero⟩

theorem controlled.one : controlled a c (1 : PowerSeries E) := by
  intro T n hn
  rw [coeff_one]
  split
  · simp only [map_one,norm_one,mul_one]
    exact ⟨fun _ => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) T]),
      (isIntegral_natCast (R := ℤ) a).pow _⟩
  · simp only [map_zero,norm_zero,mul_zero]
    exact ⟨fun _ => by positivity,isIntegral_zero⟩

theorem controlled.sums (hf : controlled a c f) (z : ℂ) (hz : ‖z‖ < 1)
    (τ : E →+* ℂ) : Summable (fun n : ℕ => τ (coeff n f) * z^n) := by
  by_cases he : z = 0
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [mem_singleton] at hn
    simp [he,zero_pow hn]
  have hs := (summable_nat_add_iff 2).mpr (summable_norm_pow_mul_geometric_of_norm_lt_one c hz)
  apply Summable.of_norm_bounded (hs.mul_right (‖z‖^2)⁻¹)
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast,pow_add]
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr he)),mul_one]
  exact mul_le_mul_of_nonneg_right (by simpa using (hf n n le_rfl).1 τ) (by positivity)

theorem controlled.trunc (hf : controlled a c f) (T : ℕ) (τ : E →+* ℂ) :
    TruncNorm τ f T ≤ (T+2:ℝ)^((c:ℝ)+1) := by
  unfold TruncNorm
  rw [Real.rpow_add (by positivity),Real.rpow_natCast,Real.rpow_one,mul_comm]
  apply le_trans (sum_le_sum (fun n hn => (hf T n (Nat.le_of_lt_succ (mem_range.mp hn))).1 τ))
  rw [sum_const,card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast;linarith

theorem coefficients {t : ℕ → ℕ} (Z : ∀ k, Fin (t k) → PowerSeries E)
    (ha : 1 ≤ a) (hc : ∀ k i, controlled a c (Z k i)) : CoefficientInput t Z := by
  refine ⟨1,map_one _,a,ha,c+1,by positivity,Eventually.of_forall ?_⟩
  intro k F h
  have hf : controlled a c F := by
    rcases h with rfl|⟨i,rfl⟩
    · exact controlled.one
    · rw [one_mul];exact hc k i
  exact ⟨hf.sums,fun T => ⟨hf.trunc T,fun n hn => (hf T n hn).2⟩⟩
