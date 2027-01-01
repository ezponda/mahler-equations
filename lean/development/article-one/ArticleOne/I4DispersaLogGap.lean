import ArticleOne.I4DispersaAtScale
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {S : Alphabet} {A T X : ℝ} {C : ℕ}

def LinearLogs (S : Alphabet) (A X : ℝ) :=
  ∀ T : ℝ, X ≤ T → ∀ u : S → ℤ, (∀ i, |(u i : ℝ)| ≤ T/log 2) →
    let Λ := ∑ i : S, (u i : ℝ)*log (i.val : ℝ)
    Λ ≠ 0 → exp (-(A*(1+log T))) ≤ |Λ|

theorem coordLog (hs : PrimeSet S) (a : S →₀ ℕ) (h : weight (primes S) a ≤ T)
    (i : S) : (a i : ℝ) ≤ T/log 2 := by
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  have two (j : S) : (2:ℝ) ≤ j.val := by exact_mod_cast (hs j j.property).two_le
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ)<2) (two i))
    (Nat.cast_nonneg _))
  apply le_trans _ h
  exact single_le_sum (f := fun j : S => (a j : ℝ)*log (j.val : ℝ))
    (fun j _ => mul_nonneg (by positivity) (log_nonneg (by linarith [two j]))) (mem_univ i)

theorem weightGap (hs : PrimeSet S) (logs : LinearLogs S A X) (ha : 0 ≤ A)
    (hc : 2*A ≤ C) (ht : X ≤ T) (big : exp 1 ≤ T)
    (a z : S →₀ ℕ) (x : weight (primes S) a ≤ T) (y : weight (primes S) z ≤ T)
    (ne : a ≠ z) : 1/T^C ≤ |weight (primes S) a - weight (primes S) z| := by
  let u (i : S) : ℤ := (a i : ℤ)-z i
  have ub (i) : |(u i : ℝ)| ≤ T/log 2 := by
    simp only [u,Int.cast_sub,Int.cast_natCast]
    rw [abs_le]
    constructor <;> linarith [coordLog hs a x i,coordLog hs z y i,
      Nat.cast_nonneg (a i) (α := ℝ),Nat.cast_nonneg (z i) (α := ℝ)]
  have eq : ∑ i : S, (u i : ℝ)*log (i.val : ℝ) =
      weight (primes S) a - weight (primes S) z := by
    simp [weight,primes,u,sub_mul,sum_sub_distrib]
  have nz : weight (primes S) a - weight (primes S) z ≠ 0 := by
    rw [← logIndex hs,← logIndex hs]
    intro h
    have e := congrArg exp (sub_eq_zero.mp h)
    rw [exp_log (by exact_mod_cast indexPos hs a),exp_log (by exact_mod_cast indexPos hs z)] at e
    exact ne (indexInj hs (by exact_mod_cast e))
  have gap := logs T ht u ub
  dsimp only at gap
  rw [eq] at gap
  apply le_trans _ (gap nz)
  have pos := (exp_pos 1).trans_le big
  have lg : 1 ≤ log T := (le_log_iff_exp_le pos).mpr big
  rw [one_div,← exp_log (pow_pos pos C),← exp_neg,log_pow]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ log T)]
theorem gapsFromLogs (hs : PrimeSet S) (logs : LinearLogs S A X) (ha : 0 ≤ A)
    (hc : 2*A ≤ C) {Y : ℝ} (hy : max X (exp 1) ≤ Y) : SmoothGaps S (C+1) Y := by
  intro t ht a z x y
  have big := (le_max_right X (exp 1)).trans (hy.trans ht)
  have two : 2 ≤ t := by linarith [Real.add_one_le_exp (1:ℝ)]
  have tp : 0 < t := by linarith
  have h := weightGap hs logs ha hc ((le_max_left _ _).trans (hy.trans ht)) big a z x y
  have pow : 1 + t^C ≤ t^(C+1) := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ (n := C) (show 1 ≤ t by linarith)]
  constructor
  · intro ne
    exact le_trans (one_div_le_one_div_of_le (pow_pos tp C) (by linarith)) (h ne)
  · intro lt
    have ne : a ≠ z := fun e => lt.ne (congrArg (index S) e.symm)
    have l := h ne
    rw [← logIndex hs,← logIndex hs] at l
    have pz : (0 : ℝ) < index S z := by exact_mod_cast indexPos hs z
    have dx : (index S z : ℝ) < index S a := by exact_mod_cast lt
    have px := pz.trans dx
    rw [abs_of_pos (sub_pos.mpr (log_lt_log pz dx)),← log_div px.ne' pz.ne'] at l
    have step := l.trans (log_le_sub_one_of_pos (div_pos px pz))
    rw [le_sub_iff_add_le,le_div_iff₀ pz,add_mul,one_mul,one_div,inv_mul_eq_div,
      ← le_sub_iff_add_le,div_le_iff₀ (pow_pos tp C)] at step
    rw [div_le_iff₀ (pow_pos tp _)]
    nlinarith [mul_le_mul_of_nonneg_left pow (sub_nonneg.mpr dx.le)]
end I4Dispersa
