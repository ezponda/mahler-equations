import CandidateI.Thin.FinalScale

/-!
# An effective threshold for Lemma 9.14 (i)

For rational `τ`, `ω`, `C₀` the threshold `rationalThreshold` is a rational number given by a
computable formula. It bounds the closed real formula `Scales.threshold`, where `log m!` is replaced by
`m²`.
-/

set_option autoImplicit false
open CandidateI CandidateI.Thin.Final

namespace CandidateI.Direct

/-- `ℓ₀ = min(ω/2, τ/(8m), 1/4)`. -/
def rationalEll (m : ℕ) (τ ω : ℚ) : ℚ := min (ω / 2) (min (τ / (8 * m)) (1 / 4))

/-- `γ = ℓ₀ ϑ^{m-2}/(64m)`, `ϑ = 1/(8m)`. -/
def rationalGamma (m : ℕ) (τ ω : ℚ) : ℚ := rationalEll m τ ω * (1 / (8 * m)) ^ (m - 2) / (64 * m)

/-- A threshold for Lemma 9.14 (i) with `m = n + 1`. -/
def rationalThreshold (n : ℕ) (τ ω C₀ : ℚ) : ℚ :=
  if n = 0 then max 1 (max (2 * C₀ / τ + 1) (1 / ω))
  else
    let m : ℕ := n + 1
    max (max 1 (1 / (rationalEll m τ ω * (1 / (8 * m)) ^ (m - 1))))
      (max (2 * (m ^ 2 + m * C₀) / τ + 1) ((m ^ 2 + m * C₀) / (m * rationalGamma m τ ω) + 1))

theorem cast_rationalEll (m : ℕ) (τ ω : ℚ) :
    ((rationalEll m τ ω : ℚ) : ℝ) = Scales.ell m τ ω := by
  simp only [rationalEll, Scales.ell, Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

theorem cast_rationalGamma (m : ℕ) (τ ω : ℚ) :
    ((rationalGamma m τ ω : ℚ) : ℝ) = Scales.gam m τ ω := by
  simp only [rationalGamma, Scales.gam, Scales.theta, cast_rationalEll, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]

theorem log_factorial_le {m : ℕ} (hm : 0 < m) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h0 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) := Real.log_le_log h0 h1
    _ = m * Real.log m := Real.log_pow m m
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm'.le) hm'.le
    _ = (m : ℝ) ^ 2 := (sq _).symm

/-- The rational threshold is at least the real one. -/
theorem threshold_le {n : ℕ} (hn : n ≠ 0) {τ ω C₀ : ℚ} (hτ : 0 < τ) (hω : 0 < ω) :
    Scales.threshold (n + 1) τ ω C₀ ≤ (rationalThreshold n τ ω C₀ : ℝ) := by
  have hl : Real.log ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := log_factorial_le n.succ_pos
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hω' : (0 : ℝ) < ω := by exact_mod_cast hω
  have hg : 0 < Scales.gam (n + 1) (τ : ℝ) ω := by
    have h := gamm_pos n hτ' hω'
    rwa [gamm, ite_eq_right hn] at h
  have hmg : 0 < ((n + 1 : ℕ) : ℝ) * Scales.gam (n + 1) τ ω :=
    mul_pos (by exact_mod_cast n.succ_pos) hg
  have e : (rationalThreshold n τ ω C₀ : ℝ) =
      max (max 1 (1 / (Scales.ell (n + 1) τ ω * Scales.theta (n + 1) ^ (n + 1 - 1))))
        (max (2 * (((n + 1 : ℕ) : ℝ) ^ 2 + (n + 1 : ℕ) * C₀) / τ + 1)
          ((((n + 1 : ℕ) : ℝ) ^ 2 + (n + 1 : ℕ) * C₀) /
            ((n + 1 : ℕ) * Scales.gam (n + 1) τ ω) + 1)) := by
    simp only [rationalThreshold, ite_eq_right hn, Scales.theta, Rat.cast_max, Rat.cast_add,
      Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
      cast_rationalEll, cast_rationalGamma]
  rw [e, Scales.threshold]
  refine max_le_max le_rfl (max_le_max ?_ ?_)
  · have h : 2 * (Real.log (n + 1).factorial + ((n + 1 : ℕ) : ℝ) * C₀) / τ ≤
        2 * (((n + 1 : ℕ) : ℝ) ^ 2 + (n + 1 : ℕ) * C₀) / τ :=
      div_le_div_of_nonneg_right (by linarith) hτ'.le
    linarith
  · have h : (Real.log (n + 1).factorial + ((n + 1 : ℕ) : ℝ) * C₀) /
          ((n + 1 : ℕ) * Scales.gam (n + 1) τ ω) ≤
        (((n + 1 : ℕ) : ℝ) ^ 2 + (n + 1 : ℕ) * C₀) / ((n + 1 : ℕ) * Scales.gam (n + 1) τ ω) :=
      div_le_div_of_nonneg_right (by linarith) hmg.le
    linarith

/-- **Lemma 9.14 (i)** for every `m = n + 1 ≥ 1`, rational `τ`, `ω`, `C₀` and the rational
threshold; the divisors are nested for real times `≥ 1`, as printed. -/
theorem timing_effective (n : ℕ) {τ ω C₀ : ℚ} (hτ : 0 < τ) (hω : 0 < ω)
    (D : Fin (n + 1) → ℝ → ℕ) (β : Fin (n + 1) → ℝ) (pos : ∀ i t, 1 ≤ t → 0 < D i t)
    (nest : ∀ i t t', 1 ≤ t → t ≤ t' → D i t ∣ D i t')
    (hlog : ∀ i t, 1 ≤ t → |Real.log (D i t) - β i * t| ≤ C₀)
    (hβ : ∀ i, i ≠ Fin.last n → 1 - gamm n τ ω ≤ β i) (hβm : τ ≤ β (Fin.last n)) {T : ℝ}
    (hT : (rationalThreshold n τ ω C₀ : ℝ) ≤ T) :
    ∃ t : ℤ, T ≤ t ∧ (t : ℝ) ≤ (1 + ω) * T ∧ ∀ x, ¬ Nested.BadRow D (gamm n τ ω) t x := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hω' : (0 : ℝ) < ω := by exact_mod_cast hω
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT' : max 1 (max (2 * (C₀ : ℝ) / τ + 1) (1 / ω)) ≤ T := by
      simpa only [rationalThreshold, ↓reduceIte, Rat.cast_max, Rat.cast_add, Rat.cast_div,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one] using hT
    have h2 := (le_max_right _ _).trans hT'
    have h := Nested.one (D := D) (C₀ := C₀) hτ' hω' (fun t ht => pos 0 t ht) (fun t ht => by
      have h := (abs_le.mp (hlog 0 t ht)).1
      have hb : (τ : ℝ) ≤ β 0 := hβm
      nlinarith) ((le_max_left _ _).trans hT') ((le_max_left _ _).trans h2)
        ((le_max_right _ _).trans h2)
    exact ⟨⌈T⌉, by simpa [gamm] using h⟩
  · have hγ : gamm n (τ : ℝ) ω = Scales.gam (n + 1) τ ω := by
      rw [gamm, ite_eq_right hn.ne']
    rw [hγ] at hβ ⊢
    exact Scales.timing n hn hτ' hω' D β pos nest hlog hβ hβm
      ((threshold_le hn.ne' hτ hω).trans hT)

end CandidateI.Direct
