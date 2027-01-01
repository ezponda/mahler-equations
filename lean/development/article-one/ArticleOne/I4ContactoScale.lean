import ArticleOne.I4ContactoGeometry
open Real
namespace I4Contacto
theorem localMeasure {K C B h a value : ℝ} (k : 1 ≤ K) (c : 0 ≤ C) (b : 0 ≤ B)
    (hp : 0 < h) (large : log K + 1 ≤ log h) (large' : log 2 ≤ log (log h))
    (ha : 0 ≤ a) (M₀ : ℕ) (threshold : M₀ ≤ ⌈log (K*h)⌉₊)
    (available : ℝ → Prop)
    (scale : ∀ M : ℕ, M₀ ≤ M → ∃ H : ℝ, available H ∧ 0 < H ∧
      (M : ℝ) ≤ log H ∧ log H ≤ M + B*(log M)^a)
    (transfer : ∀ H, available H → K*h ≤ H → exp (-(C*H)) ≤ value) :
    exp (-(C * K * exp 1 * h * exp ((B*2^a)*(log (log h))^a))) ≤ value := by
  let M := ⌈log (K*h)⌉₊
  obtain ⟨H,ok,hH,lo,hi⟩ := scale M threshold
  have kp : 0 < K := by linarith
  have lk := log_nonneg k
  have lkh := log_mul kp.ne' hp.ne'
  have ceil : log (K*h) ≤ (M : ℝ) := Nat.le_ceil _
  have bottom : K*h ≤ H := by
    rw [← log_le_log_iff (mul_pos kp hp) hH]
    exact ceil.trans lo
  apply le_trans _ (transfer H ok bottom)
  have upper : (M : ℝ) < log (K*h)+1 := Nat.ceil_lt_add_one (by linarith)
  have pos : 1 ≤ (M : ℝ) := by linarith
  have logM : log M ≤ 2*log (log h) := by
    have t := log_le_log (x := (M : ℝ)) (y := 2*log h) (by linarith) (by linarith)
    rw [log_mul (by norm_num) (by linarith)] at t
    linarith
  have power := rpow_le_rpow (log_nonneg pos) logM ha
  rw [mul_rpow (by norm_num) (by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)])] at power
  have bound : log H ≤ log (K*h)+1+(B*2^a)*(log (log h))^a := by
    nlinarith [mul_le_mul_of_nonneg_left power b]
  have e := exp_le_exp.mpr bound
  rw [exp_log hH,exp_add,exp_add,exp_log (mul_pos kp hp)] at e
  rw [exp_le_exp,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left e c).trans_eq (by ring)

noncomputable def beta := log 3 / log 2 - 1
noncomputable def exponent := 1 + 1 / beta
lemma betaPos : 0 < beta := by
  have p := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold beta
  rw [sub_pos,lt_div_iff₀ p,one_mul]
  exact log_lt_log (by norm_num) (by norm_num)

lemma widthPower {Z δ κ : ℝ} (z : 0 < Z) :
    κ * Z / (δ * Z ^ (-(1/beta))) = κ/δ * Z ^ exponent := by
  rw [exponent,rpow_add z,rpow_one,rpow_neg z.le]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

lemma bandPower {Z δ : ℝ} (z : 0 < Z) (d : 0 < δ) :
    (δ * Z ^ (-(1/beta))) ^ (-beta) = δ ^ (-beta) * Z := by
  rw [mul_rpow d.le (rpow_nonneg z.le _),← rpow_mul z.le,neg_mul_neg,
    one_div,inv_mul_cancel₀ betaPos.ne',rpow_one]

lemma scaleLoss {M H H₀ A E q : ℝ} (m : 1 ≤ log M) (hq : 0 ≤ q) (e : 0 ≤ E)
    (base : log H₀ - M ≤ A * log M ^ exponent + q)
    (rays : log H - log H₀ ≤ E * log M) :
    log H ≤ M + (A+q+E)*log M^exponent := by
  have one : 1 ≤ exponent := le_add_of_nonneg_right (div_nonneg zero_le_one betaPos.le)
  have z : log M ≤ log M ^ exponent := by
    simpa using rpow_le_rpow_of_exponent_le m one
  nlinarith [mul_le_mul_of_nonneg_left z e,
    mul_le_mul_of_nonneg_left (m.trans z) hq]

lemma entropyIdentity : (2 : ℝ) ^ (1+beta) = 3 := by
  have p := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [beta, Real.rpow_def_of_pos (by norm_num)]
  have t : log 2 * (1+(log 3/log 2-1)) = log 3 := by field_simp; ring
  rw [t,exp_log (by norm_num)]

theorem faceMeasure {K C A E q h value : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (a : 0 ≤ A) (e : 0 ≤ E) (q₀ : 0 ≤ q)
    (hp : 0 < h) (large : log K + 1 ≤ log h) (large' : log 2 ≤ log (log h))
    (M₀ : ℕ) (threshold : M₀ ≤ ⌈log (K*h)⌉₊)
    (available : ℝ → Prop)
    (scale : ∀ M : ℕ, M₀ ≤ M → ∃ H H₀ : ℝ, available H ∧ 0 < H ∧
      1 ≤ log M ∧ (M : ℝ) ≤ log H₀ ∧ log H₀ ≤ log H ∧
      log H₀ - M ≤ A * log M ^ exponent + q ∧ log H - log H₀ ≤ E * log M)
    (transfer : ∀ H, available H → K*h ≤ H → exp (-(C*H)) ≤ value) :
    exp (-(C*K*exp 1*h*exp (((A+q+E)*2^exponent)*(log (log h))^exponent))) ≤ value := by
  apply localMeasure k c (add_nonneg (add_nonneg a q₀) e) hp large large'
    (add_nonneg zero_le_one (div_nonneg zero_le_one betaPos.le)) M₀ threshold available _ transfer
  intro M hm
  obtain ⟨H,H₀,ok,p,m,lo,hh,u,v⟩ := scale M hm
  exact ⟨H,ok,p,lo.trans hh,scaleLoss m q₀ e u v⟩
