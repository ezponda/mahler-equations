import ArticleOne.I4ContactoScale
open Real
namespace I4Contacto
noncomputable section

theorem shiftedFaceBound {C₁ C₂ j W h₀ : ℝ} (p₁ : 0 < C₁) (p₂ : 0 < C₂)
    (pj : 0 ≤ j) (pW : 1 ≤ W) :
    ∃ C₁' C₂' h₀' : ℝ, 0 < C₁' ∧ 0 < C₂' ∧ h₀ ≤ h₀' ∧
      ∀ h V : ℝ, h₀' ≤ h →
        exp (-(C₁*(h+j)*exp (C₂*(log (log (h+j)))^exponent))) ≤ W*V →
        exp (-(C₁'*h*exp (C₂'*(log (log h))^exponent))) ≤ V := by
  have pe : 0 ≤ exponent := (by unfold exponent; have := betaPos; positivity : 0 < exponent).le
  let C₁' := 2*C₁+log W
  let C₂' := C₂*2^exponent
  refine ⟨C₁',C₂',max h₀ (max j (exp (exp 1))),?_,?_,le_max_left _ _,?_⟩
  · dsimp [C₁']
    linarith [log_nonneg pW]
  · dsimp [C₂']
    positivity
  intro h V hh estimate
  have jh : j ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have huge : exp (exp 1) ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hp := (exp_pos _).trans_le huge
  have he : exp 1 ≤ log h := by simpa using log_le_log (exp_pos _) huge
  have one : 1 ≤ log (log h) := by simpa using log_le_log (exp_pos _) he
  have oneh : 1 ≤ h := (one_le_exp (by positivity)).trans huge
  have expOne : 1 ≤ exp 1 := one_le_exp zero_le_one
  have logTwo : log 2 ≤ 1 := by
    have v := add_one_le_exp (1:ℝ)
    have w := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ exp 1)
    simpa using w
  have logp : 0 < log h := (exp_pos _).trans_le he
  have hshift : h ≤ h+j := le_add_of_nonneg_right pj
  have shiftpos : 0 < h+j := hp.trans_le hshift
  have shiftbound : h+j ≤ 2*h := by linarith
  have logs : log (h+j) ≤ 2*log h := by
    have q := log_le_log shiftpos shiftbound
    rw [log_mul (by norm_num) hp.ne'] at q
    linarith [logTwo, (show 1 ≤ log h from expOne.trans he)]
  have lshift : 0 < log (h+j) := logp.trans_le (log_le_log hp hshift)
  have llogs : log (log (h+j)) ≤ 2*log (log h) := by
    have q := log_le_log lshift logs
    rw [log_mul (by norm_num) logp.ne'] at q
    linarith [logTwo]
  have nn : 0 ≤ log (log (h+j)) := log_nonneg (expOne.trans (he.trans (log_le_log hp hshift)))
  have rp := rpow_le_rpow nn llogs pe
  rw [mul_rpow (by norm_num) (by linarith)] at rp
  let E := exp (C₂'*(log (log h))^exponent)
  have expbound : exp (C₂*(log (log (h+j)))^exponent) ≤ E := by
    apply exp_le_exp.mpr
    dsimp [C₂']
    nlinarith only [mul_le_mul_of_nonneg_left rp p₂.le]
  have pE : 1 ≤ E := one_le_exp (mul_nonneg (by dsimp [C₂']; positivity)
    (rpow_nonneg (by linarith) _))
  have before : C₁*(h+j)*exp (C₂*(log (log (h+j)))^exponent) ≤ 2*C₁*(h*E) := by
    calc
      _ ≤ C₁*(h+j)*E := mul_le_mul_of_nonneg_left expbound (mul_nonneg p₁.le shiftpos.le)
      _ ≤ C₁*(2*h)*E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left shiftbound p₁.le) (by linarith)
      _ = _ := by ring
  have hE : 1 ≤ h*E := by simpa using mul_le_mul oneh pE (by norm_num) hp.le
  have absorption : log W ≤ log W*(h*E) := by
    simpa using mul_le_mul_of_nonneg_left hE (log_nonneg pW)
  have total : log W-C₁'*h*E ≤ -(C₁*(h+j)*exp (C₂*(log (log (h+j)))^exponent)) := by
    dsimp only [C₁']
    nlinarith only [before,absorption]
  have bound := exp_le_exp.mpr total
  rw [sub_eq_add_neg,exp_add,exp_log (by linarith)] at bound
  exact le_of_mul_le_mul_left (bound.trans estimate) (by linarith)
