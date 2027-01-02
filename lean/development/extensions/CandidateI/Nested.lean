import Mathlib

/-!
# Lemma `thintiming` (nested scales): part (ii) and the case `m = 1` of part (i)

Article I, Section `thinnest` (`papers/I/thin.tex`). A *bad row* at time `t`
for positive integers `D_1(t), ..., D_m(t)` and a parameter `γ > 0` is an
`x ∈ ℤ^m` with

  `D_i(t) ∣ x_i`, `|x_i| ≤ e^{(1+γ)t}`, `0 < |x_1 + ... + x_m| ≤ e^{γt}`.

This file proves

* `persist` (part (ii)): if `t` admits no bad row with parameter `γ`, then no
  real `t' ∈ [t, (1+γ/3)t]` admits a bad row with parameter `γ/3`; only the
  nesting `D_i(t) ∣ D_i(t')` for `t ≤ t'` and `0 < γ ≤ 3` are used
  (the printed `γ` is at most `1`);
* `one` (part (i) for `m = 1`, with `γ = τ/2`): for `T` beyond an explicit
  threshold, the integer `⌈T⌉ ∈ [T, (1+ω)T]` admits no bad row.

Part (i) for `m ≥ 2` (tree of intervals and determinants; see
`CandidateI.Cramer`) is `CandidateI.Scales.timing`.
-/

set_option autoImplicit false

namespace CandidateI.Nested

open Real

/-- A bad row at time `t` with parameter `γ`. -/
def BadRow {m : ℕ} (D : Fin m → ℝ → ℕ) (γ t : ℝ) (x : Fin m → ℤ) : Prop :=
  (∀ i, (D i t : ℤ) ∣ x i) ∧ (∀ i, |(x i : ℝ)| ≤ exp ((1 + γ) * t)) ∧
    0 < |((∑ i, x i : ℤ) : ℝ)| ∧ |((∑ i, x i : ℤ) : ℝ)| ≤ exp (γ * t)

/-- **Lemma `thintiming`(ii).** -/
theorem persist {m : ℕ} (D : Fin m → ℝ → ℕ) (nest : ∀ i t t', t ≤ t' → D i t ∣ D i t')
    {γ t t' : ℝ} (hγ0 : 0 < γ) (hγ3 : γ ≤ 3)
    (no : ∀ x, ¬ BadRow D γ t x) (h1 : t ≤ t') (h2 : t' ≤ (1 + γ / 3) * t) :
    ∀ x, ¬ BadRow D (γ / 3) t' x := by
  rintro x ⟨hd, hx, hs0, hs⟩
  apply no x
  refine ⟨fun i => (Int.natCast_dvd_natCast.mpr (nest i t t' h1)).trans (hd i), fun i => ?_, hs0, ?_⟩
  · refine (hx i).trans (exp_le_exp.mpr ?_)
    have : (1 + γ / 3) * t' ≤ (1 + γ / 3) * ((1 + γ / 3) * t) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  · refine hs.trans (exp_le_exp.mpr ?_)
    have : γ / 3 * t' ≤ γ / 3 * ((1 + γ / 3) * t) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith

/-- **Lemma `thintiming`(i) for `m = 1`**, with `γ = τ/2`: if
`log D(t) ≥ τ t - C₀` for `t ≥ 1`, then for `T ≥ max(1, 2C₀/τ + 1, 1/ω)` the
integer `⌈T⌉` lies in `[T, (1+ω)T]` and admits no bad row. -/
theorem one (D : Fin 1 → ℝ → ℕ) {τ ω C₀ : ℝ} (hτ : 0 < τ) (hω : 0 < ω)
    (pos : ∀ t, 1 ≤ t → 0 < D 0 t)
    (low : ∀ t, 1 ≤ t → τ * t - C₀ ≤ log (D 0 t)) {T : ℝ} (hT1 : 1 ≤ T)
    (hTC : 2 * C₀ / τ + 1 ≤ T) (hTω : 1 / ω ≤ T) :
    T ≤ (⌈T⌉ : ℝ) ∧ (⌈T⌉ : ℝ) ≤ (1 + ω) * T ∧ ∀ x, ¬ BadRow D (τ / 2) ⌈T⌉ x := by
  have c1 : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
  have c2 : (⌈T⌉ : ℝ) ≤ T + 1 := (Int.ceil_lt_add_one T).le
  have hωT : 1 ≤ ω * T := by
    rw [div_le_iff₀ hω] at hTω
    linarith
  refine ⟨c1, by nlinarith, ?_⟩
  rintro x ⟨hd, -, hs0, hs⟩
  set t : ℝ := ((⌈T⌉ : ℤ) : ℝ)
  have t1 : 1 ≤ t := hT1.trans c1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs0 hs
  have x0 : x 0 ≠ 0 := by
    intro z
    rw [z, Int.cast_zero, abs_zero] at hs0
    exact lt_irrefl 0 hs0
  have dle : (D 0 t : ℤ) ≤ |x 0| := Int.le_of_dvd (abs_pos.mpr x0) ((dvd_abs _ _).mpr (hd 0))
  have dle' : (D 0 t : ℝ) ≤ |(x 0 : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast dle
  have dpos : (0 : ℝ) < D 0 t := by exact_mod_cast pos t t1
  have hlog : log (D 0 t) ≤ τ / 2 * t :=
    (log_le_log dpos (dle'.trans hs)).trans (by rw [log_exp])
  have := low t t1
  have hC : 2 * C₀ / τ < t := by linarith
  rw [div_lt_iff₀ hτ] at hC
  linarith

end CandidateI.Nested
