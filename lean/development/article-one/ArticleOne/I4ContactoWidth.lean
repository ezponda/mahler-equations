import ArticleOne.I4ContactoPoint
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section

lemma ceilProduct {C x M t : ℝ} (p : 0 ≤ M) (l : 0 ≤ t) (pc : 0 ≤ C) (px : 0 ≤ x)
    (c : C ≤ exp M) (h : x ≤ exp t) :
    (⌈C*x⌉₊:ℝ) ≤ exp (M+t+1) := by
  have a := mul_le_mul c h px (exp_pos _).le
  rw [← exp_add] at a
  have b := Nat.ceil_lt_add_one (mul_nonneg pc px)
  rw [exp_add (M+t)]
  nlinarith [one_le_exp_iff.mpr (add_nonneg p l),add_one_le_exp (1:ℝ)]

lemma widthBudget {N m u b : ℕ} {C W Z t H M h : ℝ}
    (p : 1 ≤ M) (ph : 0 ≤ h) (pc : 0 ≤ C) (pw : 0 ≤ W) (pz : 0 ≤ Z)
    (maxi : 0 ≤ t) (a : (N:ℝ) ≤ exp (6*M)) (l : (m:ℝ) ≤ exp M)
    (c : C ≤ exp M) (w : W ≤ exp M)
    (small : (u:ℝ) ≤ exp H) (q : Z ≤ exp (t-H)) (sub : H ≤ t)
    (big : (b:ℝ) ≤ exp t) :
    log ((2*(N*u*⌈C*Z⌉₊+m*b*⌈C*(exp h*W)⌉₊)+1:ℕ):ℝ) ≤ t+h+15*M := by
  have pm : 0 ≤ M := by linarith
  have z := ceilProduct pm (sub_nonneg.mpr sub) pc pz c q
  have v := ceilProduct (x := exp h*W) pm (add_nonneg ph pm) pc (mul_nonneg (exp_pos _).le pw) c
    (by rw [exp_add]; exact mul_le_mul_of_nonneg_left w (exp_pos _).le)
  let A := t+h+9*M
  have one : (1:ℝ) ≤ exp A := one_le_exp_iff.mpr (by unfold A; linarith)
  have f : (N:ℝ)*u*⌈C*Z⌉₊ ≤ exp A := by
    refine le_trans (mul_le_mul (mul_le_mul a small (by positivity) (by positivity)) z
      (by positivity) (by positivity)) ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold A
    linarith
  have g : (m:ℝ)*b*⌈C*(exp h*W)⌉₊ ≤ exp A := by
    refine le_trans (mul_le_mul (mul_le_mul l big (by positivity) (by positivity)) v
      (by positivity) (by positivity)) ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold A
    linarith
  apply (log_le_iff_le_exp (by positivity)).mpr
  push_cast
  rw [show t+h+15*M = A+6*M by unfold A; ring,exp_add]
  nlinarith [add_one_le_exp (6*M)]

lemma logFloor (x : ℝ) : x ≤ log (⌊exp x⌋₊+1:ℝ) := by
  exact (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
