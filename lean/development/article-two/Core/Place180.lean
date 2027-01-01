import Core.Main117
noncomputable section
namespace II180
open Finset Real
variable {V : Type} [NormedField V] [CompleteSpace V]
theorem geometric (f : ℕ → V) (B : ℝ)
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
theorem compare_at_scale (c : ℕ → V) (x : V) (e ρ κ G A : ℝ)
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

theorem price (a d n : ℕ) (c : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ c) :
    ((a ^ ⌈c*log (n+2:ℝ)⌉₊:ℕ):ℝ)^d ≤ exp (d*(c*log (n+2:ℝ)+1)*log a) := by
  have ap : 0 < a := ha
  have la := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have p := log_nonneg (show (1:ℝ) ≤ n+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have e := exp_log (show (0:ℝ) < a by positivity)
  rw [Nat.cast_pow]
  conv_lhs => rw [← e,← exp_nat_mul,← exp_nat_mul]
  rw [exp_le_exp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (show 0 ≤ c*log (n+2:ℝ) by positivity)).le (by positivity)) la

theorem tailPrice (a d n w : ℕ) (c H A : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hw : log (w+2:ℝ) ≤ H) (hD : d*(c*H+1)*log a ≤ A)
    (hL : (d:ℝ)*c*log a ≤ A) :
    ((a ^ ⌈c*log ((n+1+w:ℕ)+2:ℝ)⌉₊:ℕ):ℝ)^d ≤ exp (A*(1+log (n+2:ℝ))) := by
  refine (price a d _ c ha hc).trans (exp_le_exp.mpr ?_)
  have l : log ((n+1+w:ℕ)+2:ℝ) ≤ H+log (n+2:ℝ) := by
    refine le_trans ?_ (add_le_add_left hw _)
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) w]
  have la := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have ln := log_nonneg (show (1:ℝ) ≤ n+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ (d:ℝ)*c*log a by positivity),
    mul_le_mul_of_nonneg_right hL ln]
end II180
