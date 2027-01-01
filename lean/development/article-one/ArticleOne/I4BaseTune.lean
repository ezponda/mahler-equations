import ArticleOne.I4BaseFirst
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical
variable {S : Alphabet} {p₀ : ℕ} {δ A C : ℝ}

def chooseH (A h : ℝ) := ⌈A*h⌉₊
theorem growH (ap : 1 ≤ A) : Tendsto (chooseH A) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n:ℝ)] with h l
  exact Nat.cast_le (α := ℝ) |>.mp (l.trans ((le_mul_of_one_le_left
    ((Nat.cast_nonneg _).trans l) ap).trans (Nat.le_ceil _)))

theorem tune (s : Scheme S p₀) (dp : 0 < δ) (ap : 1 ≤ A) (cp : 0 < C) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ᶠ h : ℝ in atTop,
      C * limit (chooseH A h) (s.m (chooseH A h)) δ ≤
        B*h * exp (B*(log h)^(1-η)) := by
  let η := min δ (1/2)
  let r := 1/2-η/2
  have ep : 0 < η := lt_min dp (by norm_num)
  have rp : 0 ≤ r := by unfold r; linarith [show η ≤ 1/2 from min_le_right _ _]
  let B := max (C*(A+1)) ((4*(p₀:ℝ))^r)
  have pa := zero_lt_one.trans_le ap
  have bp : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨B,η,bp,ep,?_⟩
  filter_upwards [(growH ap).eventually (s.good 1 one_pos),eventually_ge_atTop (A+1)]
    with h g l
  let H := chooseH A h
  have h1 : 1 ≤ h := by linarith
  have hp := zero_lt_one.trans_le h1
  have hH : h ≤ H := (le_mul_of_one_le_left hp.le ap).trans (Nat.le_ceil _)
  have ph := hp.trans_le hH
  have u : (H:ℝ) ≤ (A+1)*h := by
    apply (Nat.ceil_lt_add_one (mul_nonneg pa.le hp.le)).le.trans
    linarith
  have x : log H ≤ 2*log h := by
    have t := log_le_log ph (u.trans ((mul_le_mul_of_nonneg_right l hp.le).trans_eq (sq h).symm))
    simpa [log_pow] using t
  have mm : (s.m H:ℝ) ≤ 4*p₀*(log h)^2 := by
    have sqle := pow_le_pow_left₀ (log_nonneg (h1.trans hH)) x 2
    have t := g.upper.le
    change (s.m H:ℝ) ≤ p₀*(log H)^2 at t
    linarith only [t,mul_le_mul_of_nonneg_left sqle (Nat.cast_nonneg (α := ℝ) p₀)]
  have mp : (1:ℝ) ≤ s.m H := by exact_mod_cast g.pos
  have v : (s.m H:ℝ)^(1/2-δ/2) ≤ B*(log h)^(1-η) := by
    apply (rpow_le_rpow_of_exponent_le mp (show 1/2-δ/2 ≤ r by
      unfold r; linarith [show η ≤ δ from min_le_left _ _])).trans
    apply (rpow_le_rpow (Nat.cast_nonneg _) mm rp).trans
    rw [mul_rpow (by positivity) (sq_nonneg _),← rpow_natCast_mul (log_nonneg h1),
      show (↑(2:ℕ):ℝ)*r = 1-η by unfold r; push_cast; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (log_nonneg h1) _)
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos (upperCut H (s.m H) δ)).le) cp.le).trans
  rw [upperCut,exp_add,exp_log ph,← mul_assoc]
  have z : C*H ≤ B*h := (mul_le_mul_of_nonneg_left u cp.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  exact mul_le_mul z (exp_le_exp.mpr v) (exp_pos _).le (by positivity)
end I4Base.First
