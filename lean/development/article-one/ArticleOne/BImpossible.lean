import ArticleOne.BBillSize
noncomputable section
namespace I6B
open ArticleI Real Filter
open scoped Classical Topology

theorem log_gap {A ε : ℝ} (p : 0 < A) (e : 0 < ε) :
    ∃ n : ℕ, A*(1+Real.log (n+2 : ℕ)) < ε*(n+2 : ℕ) := by
  have H := Real.isLittleO_log_id_atTop.bound (show 0 < ε/(2*A) by positivity)
  obtain ⟨x,h⟩ := eventually_atTop.1 H
  obtain ⟨n,hn⟩ := exists_nat_gt (max x (2*A/ε))
  refine ⟨n,?_⟩
  let y := ((n+2 : ℕ) : ℝ)
  have hy : (n : ℝ) < y := by unfold y; push_cast; linarith
  have big : 2*A < y*ε := (div_lt_iff₀ e).mp (((le_max_right _ _).trans_lt hn).trans hy)
  have nn : 0 ≤ y := by unfold y; positivity
  have E := h y (((le_max_left _ _).trans_lt hn).trans hy).le
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg nn] at E
  have V := (le_abs_self _).trans E
  rw [div_mul_eq_mul_div] at V
  have W := (le_div_iff₀ (by positivity : 0 < 2*A)).mp V
  change A*(1+Real.log y) < ε*y
  nlinarith

theorem impossible {J : ℕ → ℕ} {r F : ℕ} {rate : ℝ} (p : 0 < rate)
    (_pf : 0 < F) (pay : Real.log 2 / F < rate/4)
    (lower : ∀ n, (n+2)^(r+1) ≤ J n) (c : ℕ)
    (h : ∀ n, (J n : ℝ)*(rate/2) ≤ (J n : ℝ)/F * Real.log 2 +
      (10*((c : ℝ)+1)^2) * ((n+2 : ℕ) : ℝ)^r * (1+Real.log (n+2 : ℕ))) : False := by
  obtain ⟨n,hn⟩ := log_gap (show 0 < 10*((c : ℝ)+1)^2 by positivity)
    (show 0 < rate/4 by positivity)
  have low : ((n+2 : ℕ) : ℝ)^(r+1) ≤ J n := by exact_mod_cast lower n
  rw [pow_succ] at low
  have L := mul_le_mul_of_nonneg_right low (show 0 ≤ rate/4 by positivity)
  have G := mul_lt_mul_of_pos_left hn (show 0 < ((n+2 : ℕ) : ℝ)^r by positivity)
  have Q : (J n : ℝ)/F * Real.log 2 ≤ J n * (rate/4) := by
    rw [div_mul_eq_mul_div,mul_div_assoc _ (Real.log 2)]
    exact mul_le_mul_of_nonneg_left pay.le (by positivity)
  nlinarith only [L,G,Q,h n]

theorem choose_F (rate : ℝ) (p : 0 < rate) :
    ∃ F : ℕ, 0 < F ∧ Real.log 2 / F < rate/4 := by
  obtain ⟨F,h⟩ := exists_nat_gt (Real.log 2 / (rate/4))
  have pos : (0 : ℝ) < F := lt_of_le_of_lt (by positivity) h
  exact ⟨F,by exact_mod_cast pos,(div_lt_iff₀ pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity : 0 < rate/4)).mp h)⟩
end I6B
