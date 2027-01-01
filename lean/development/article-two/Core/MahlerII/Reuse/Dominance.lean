import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The final analytic comparison in Article II, Section 7.
The coefficients are reindexed at the first nonzero term. The hypotheses
on the leading term and the tail come from the separate arithmetic and
multiplicity arguments. This file does not establish those hypotheses. -/

namespace ArticleII.Dominance

open Real Filter Asymptotics

/-- A geometric majorant for the normalized tail rules out cancellation. -/
theorem geometric (f : ℕ → ℂ) (B : ℝ)
    (h : ∀ n : ℕ, ‖f (n + 1)‖ ≤ B * (1/2 : ℝ)^n)
    (h0 : 2 * B < ‖f 0‖) :
    Summable f ∧ (∑' n, f n) ≠ 0 := by
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  have hl : (1/2 : ℝ) < 1 := by norm_num
  have hg := (summable_geometric_of_lt_one hp hl).mul_left B
  have hs : Summable (fun n : ℕ => f (n+1)) := .of_norm_bounded hg h
  have hn : Summable (fun n : ℕ => ‖f (n+1)‖) := by
    refine Summable.of_norm_bounded hg ?_
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact h n
  have hf : Summable f := (summable_nat_add_iff 1).mp hs
  have ht : ‖∑' n : ℕ, f (n+1)‖ < ‖f 0‖ := by
    refine lt_of_le_of_lt (norm_tsum_le_tsum_norm hn) ?_
    refine lt_of_le_of_lt (hn.tsum_le_tsum h hg) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hp hl]
    norm_num
    linarith
  refine ⟨hf, fun hz => ?_⟩
  rw [hf.tsum_eq_zero_add] at hz
  have he : f 0 = -(∑' n : ℕ, f (n+1)) := eq_neg_of_add_eq_zero_left hz
  rw [he, norm_neg] at ht
  exact lt_irrefl _ ht

/-- At one scale, the same error A controls the norm loss and the
coefficient growth. The surplus log 2 absorbs the whole geometric tail. -/
theorem compare_at_scale (c : ℕ → ℂ) (x : ℂ) (e ρ κ G A : ℝ)
    (he : 1 ≤ e) (hρ : 0 ≤ ρ) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hmargin : 3*A + log 2 < (κ - e*ρ)*G)
    (hx : ‖x‖ = exp (-κ*G))
    (h0 : exp (-((e-1)*ρ*G) - A) ≤ ‖c 0‖)
    (hc : ∀ n : ℕ, ‖c (n+1)‖ ≤ exp (ρ*G + A*(1 + log ((n : ℝ)+2)))) :
    Summable (fun n : ℕ => c n * x^n) ∧ (∑' n : ℕ, c n * x^n) ≠ 0 := by
  have hpos : 0 ≤ e*ρ*G := mul_nonneg (mul_nonneg (by linarith) hρ) hG
  have hhalf : exp (A - κ*G) ≤ 1 / 2 := by
    have hl : A - κ*G ≤ -log 2 := by linarith
    have h := Real.exp_le_exp.mpr hl
    rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at h
  apply geometric _ (exp (ρ*G + 2*A - κ*G))
  · intro n
    rw [norm_mul, norm_pow, hx]
    calc
      _ ≤ exp (ρ*G + A*(1 + log ((n : ℝ)+2))) * exp (-κ*G)^(n+1) :=
        mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (exp_pos _).le _)
      _ ≤ exp (ρ*G + 2*A - κ*G) * exp (A - κ*G)^n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
        have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n+2 by positivity)
        linarith [mul_le_mul_of_nonneg_left hl hA]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hhalf n)
        (exp_pos _).le
  · simp only [pow_zero, mul_one]
    apply lt_of_lt_of_le _ h0
    calc
      _ = exp (log 2 + (ρ*G + 2*A - κ*G)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ < _ := Real.exp_lt_exp.mpr (by linarith)

/-- If the logarithmic error is little-o of the scale, the strict
embedding margin gives nonvanishing for all sufficiently large scales. -/
theorem eventual (c : ℕ → ℕ → ℂ) (x : ℕ → ℂ) (G A : ℕ → ℝ) (e ρ κ : ℝ)
    (he : 1 ≤ e) (hρ : 0 ≤ ρ) (hκ : e*ρ < κ)
    (hG : Tendsto G atTop atTop) (hA : A =o[atTop] G)
    (ha : ∀ᶠ k in atTop, 0 ≤ A k)
    (hx : ∀ᶠ k in atTop, ‖x k‖ = exp (-κ*G k))
    (h0 : ∀ᶠ k in atTop, exp (-((e-1)*ρ*G k) - A k) ≤ ‖c k 0‖)
    (hc : ∀ᶠ k in atTop, ∀ n : ℕ, ‖c k (n+1)‖ ≤
      exp (ρ*G k + A k*(1 + log ((n : ℝ)+2)))) :
    ∀ᶠ k in atTop, Summable (fun n : ℕ => c k n * x k^n) ∧
      (∑' n : ℕ, c k n * x k^n) ≠ 0 := by
  have hd : 0 < κ - e*ρ := sub_pos.mpr hκ
  have herr := hA.def (show 0 < (κ - e*ρ)/6 by linarith)
  have hg := hG.eventually (eventually_gt_atTop (2*log 2/(κ - e*ρ)))
  have hp := hG.eventually (eventually_ge_atTop (0 : ℝ))
  filter_upwards [ha, hx, h0, hc, herr, hg, hp] with k hak hxk h0k hck hek hgk hpk
  refine compare_at_scale (c k) (x k) e ρ κ (G k) (A k) he hρ hpk hak ?_ hxk h0k hck
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hak, abs_of_nonneg hpk] at hek
  have hbig := (div_lt_iff₀ hd).mp hgk
  linarith

end ArticleII.Dominance
