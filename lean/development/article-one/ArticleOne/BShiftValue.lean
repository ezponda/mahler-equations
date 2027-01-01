import ArticleOne.BLeadingInt
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
namespace I6B
open ArticleI Metric
open scoped Classical
variable {f : Series} {R : ℝ} {w : ℕ}

def shiftValue (f : Series) (w : ℕ) (z : ℂ) :=
  ∑' n : ℕ, embed (PowerSeries.coeff (n+w) f)*z^n

theorem shift_zero (f : Series) (w : ℕ) :
    shiftValue f w 0 = embed (PowerSeries.coeff w f) := by
  rw [shiftValue,tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

theorem value_factor (ord : f.order = w) (z : ℂ) (h : Summable (term f z)) :
    value f z = z^w * shiftValue f w z := by
  have E : ∑ i ∈ Finset.range w, term f z i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have H : (i : ℕ∞) < f.order := by rw [ord]; exact_mod_cast Finset.mem_range.mp hi
    simp [term,PowerSeries.coeff_of_lt_order i H]
  rw [value,← h.sum_add_tsum_nat_add w,E,zero_add,shiftValue,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [term,pow_add]
  ring

theorem shift_analytic (conv : Converges f) (w : ℕ) (p : 0 ≤ R) (h : R < 1) :
    AnalyticOnNhd ℂ (shiftValue f w) (closedBall 0 |R|) := by
  obtain ⟨r,lt,hr⟩ := exists_between h
  have pr : 0 < r := p.trans_lt lt
  have su := conv (r : ℂ) (by simpa [abs_of_pos pr] using hr)
  have S := ((summable_nat_add_iff w).mpr su).div_const (r^w)
  have hd : DifferentiableOn ℂ (shiftValue f w) (ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n z => embed (PowerSeries.coeff (n+w) f)*z^n) S _ isOpen_ball
    · intro n z hz
      rw [mem_ball,dist_zero_right] at hz
      simp only [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr,pow_add,
        ← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ pr.ne')]
      gcongr
    intro i; fun_prop
  intro z hz
  rw [mem_closedBall,abs_of_nonneg p] at hz
  exact hd.analyticAt (isOpen_ball.mem_nhds (mem_ball.mpr (hz.trans_lt lt)))
end I6B
