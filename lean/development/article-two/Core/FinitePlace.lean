import Core.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

namespace II105
open Filter Real

/-- Finite-place norm estimate from the product formula. The selected
term is w * log ‖a*c‖. The remaining finite terms are nonpositive. -/
theorem finiteLeading {F : Type*} [NormedField F] {w A : ℝ} (a c : F)
    (wpos : 0 < w) (a0 : 0 < ‖a‖) (c0 : 0 < ‖c‖) (aint : ‖a‖ ≤ 1)
    (arch rest : ℝ) (prodFormula : w * log ‖a*c‖ + rest + arch = 0)
    (hrest : rest ≤ 0) (harch : arch ≤ A) :
    exp (-A/w) ≤ ‖c‖ := by
  rw [norm_mul, log_mul a0.ne' c0.ne'] at prodFormula
  have ha := log_nonpos a0.le aint
  rw [← exp_log c0, exp_le_exp, div_le_iff₀ wpos]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos wpos.le ha]

variable {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

omit [CompleteSpace F] in
private theorem norm_partial {ι : Type*} (f : ι → F) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ i, ‖f i‖ ≤ A) (s : Finset ι) : ‖∑ i ∈ s, f i‖ ≤ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb i) ih)

/-- Nonarchimedean tail comparison, with the exponent used in Remark 4.5.
The sequence is indexed from the first nonzero coefficient. -/
theorem finiteTail (c : ℕ → F) (x : F) (A G κ : ℝ)
    (hA : 0 ≤ A) (hd : A < κ*G) (hx : ‖x‖ = exp (-κ*G))
    (h0 : exp (2*A-κ*G) < ‖c 0‖)
    (hc : ∀ n : ℕ, ‖c (n+1)‖ ≤ exp (A*(1+log ((n:ℝ)+2)))) :
    Summable (fun n : ℕ => c n * x^n) ∧ (∑' n : ℕ, c n * x^n) ≠ 0 := by
  let f (n : ℕ) := c n * x^n
  let tail (n : ℕ) := f (n+1)
  let B := exp (2*A-κ*G)
  let r := exp (A-κ*G)
  have bound (n : ℕ) : ‖tail n‖ ≤ B*r^n := by
    dsimp [tail,f,B,r]
    rw [norm_mul,norm_pow,hx]
    calc
      _ ≤ exp (A*(1+log ((n:ℝ)+2))) * exp (-κ*G)^(n+1) :=
        mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp,
          Nat.cast_add,Nat.cast_one]
        have hl := log_le_sub_one_of_pos (show (0:ℝ) < n+2 by positivity)
        linarith [mul_le_mul_of_nonneg_left hl hA]
  have rpos : 0 < r := exp_pos _
  have rl : r < 1 := exp_lt_one_iff.mpr (sub_neg.mpr hd)
  have ht : Summable tail :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one rpos.le rl).mul_left B) bound
  have hb (n : ℕ) : ‖tail n‖ ≤ B := (bound n).trans
    (mul_le_of_le_one_right (exp_nonneg _) (pow_le_one₀ rpos.le rl.le))
  have hts : ‖∑' n, tail n‖ ≤ B :=
    le_of_tendsto ht.hasSum.norm (Eventually.of_forall (norm_partial tail (exp_nonneg _) hb))
  have hf : Summable f := (summable_nat_add_iff 1).mp ht
  change Summable f ∧ (∑' n, f n) ≠ 0
  refine ⟨hf,fun hz => ?_⟩
  rw [hf.tsum_eq_zero_add] at hz
  have ee : f 0 = -(∑' n, tail n) := eq_neg_of_add_eq_zero_left hz
  have ee' := congrArg (fun y : F => ‖y‖) ee
  simp only [f,pow_zero,mul_one,norm_neg] at ee'
  exact h0.not_ge (ee'.trans_le hts)

end II105
