import ArticleOne.I4ContactoAngleFaceSupply
import Mathlib.Analysis.Complex.ExponentialBounds
open Real Filter Topology
namespace I4Contacto.Angles
noncomputable section

theorem logPowerOverLinear (r : ℝ) :
    Tendsto (fun M : ℝ => (log M)^r/M) atTop (𝓝 0) := by
  have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1 one_pos).comp tendsto_log_atTop
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M h
  change (log M)^r*exp (-(1:ℝ)*log M) = (log M)^r/M
  rw [neg_mul,one_mul,exp_neg,exp_log h,div_eq_mul_inv]

theorem eventualSmallLogs (r a b c D : ℝ) (pD : 0 < D) :
    ∀ᶠ M : ℕ in atTop, a*(log M)^r+b*log M+c < D*M := by
  have x := (logPowerOverLinear r).const_mul a
  have y : Tendsto (fun M : ℝ => log M/M) atTop (𝓝 0) := by
    simpa only [rpow_one] using logPowerOverLinear 1
  have z : Tendsto (fun M : ℝ => 1/M) atTop (𝓝 0) := by
    simpa only [rpow_zero] using logPowerOverLinear 0
  have h := (x.add (y.const_mul b)).add (z.const_mul c)
  have he : Tendsto (fun M : ℝ => a*((log M)^r/M)+b*(log M/M)+c*(1/M)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h
  have h' := (he.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds pD)
  filter_upwards [h',eventually_gt_atTop (0:ℕ)] with M x pM
  change a*((log (M:ℝ))^r/M)+b*(log (M:ℝ)/M)+c*(1/(M:ℝ)) < D at x
  have eq : a*((log (M:ℝ))^r/M)+b*(log (M:ℝ)/M)+c*(1/(M:ℝ)) =
      (a*(log (M:ℝ))^r+b*log (M:ℝ)+c)/M := by ring
  rw [eq] at x
  exact (div_lt_iff₀ (Nat.cast_pos.mpr pM)).mp x

theorem floorHalf {H : ℝ} (h : 2 ≤ H) : H/2 ≤ (⌊H⌋₊:ℝ) := by
  linarith [Nat.lt_floor_add_one H]

theorem floorSupport {H : ℝ} {M t s : ℕ} (pH : 2 ≤ H) (pM : 2 ≤ M)
    (cut : ⌊H⌋₊ ≤ t*M^s) : H/(M:ℝ)^(s+1) ≤ t := by
  have n : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hn : (2:ℝ) ≤ M := by exact_mod_cast pM
  have v : (⌊H⌋₊:ℝ) ≤ t*(M:ℝ)^s := by exact_mod_cast cut
  have u := (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mp ((floorHalf pH).trans v)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [pow_succ]
  have x := mul_le_mul_of_nonneg_left hn (show 0 ≤ (t:ℝ)*(M:ℝ)^s by positivity)
  simpa only [mul_assoc] using u.trans x

theorem roundedFaceWindow {B r : ℝ} :
    ∀ᶠ M : ℕ in atTop, ∀ {H : ℝ}, 0 < H → (M:ℝ) ≤ log H → log H ≤ M+B*(log M)^r →
      2 ≤ H ∧ M^2 < ⌊H⌋₊ ∧ ⌊H⌋₊ ≤ 4^M ∧ (M:ℝ)-1 ≤ log (⌊H⌋₊:ℝ) ∧
        log (⌊H⌋₊:ℝ) ≤ M+B*(log M)^r := by
  have l2 : log (2:ℝ) < 1 := by linarith [log_two_lt_d9]
  have l4 : 1 < log (4:ℝ) := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  have small := eventualSmallLogs r B 0 0 (log 4-1) (by linarith)
  have low := eventualSmallLogs r 0 2 (log 2) 1 one_pos
  filter_upwards [small,low,eventually_ge_atTop (2:ℕ)] with M small low m
  intro H hH h₁ h₂
  have pM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have p2 : (2:ℝ) ≤ M := by exact_mod_cast m
  have h : 2 ≤ H := (log_le_log_iff (by norm_num : (0:ℝ)<2) hH).mp
    ((show log (2:ℝ) ≤ M by linarith).trans h₁)
  have t : (M:ℝ)^2 < H/2 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_div hH.ne' (by norm_num)]
    norm_num at low ⊢
    linarith
  have fl : (0:ℝ) < (⌊H⌋₊:ℝ) := (by positivity : 0 < H/2).trans_le (floorHalf h)
  have cap : H ≤ (4:ℝ)^M := (log_le_log_iff hH (by positivity)).mp (by
    rw [log_pow]
    nlinarith only [h₂,small])
  refine ⟨h,by exact_mod_cast t.trans_le (floorHalf h),by exact_mod_cast
    ((Nat.floor_le hH.le).trans cap),?_,?_⟩
  · have z := log_le_log (by positivity : (0:ℝ)<H/2) (floorHalf h)
    rw [log_div hH.ne' (by norm_num)] at z
    linarith
  · exact (log_le_log fl (Nat.floor_le hH.le)).trans h₂

theorem shiftedFaceWindow {B r : ℝ} (pB : 0 ≤ B) (pr : 0 ≤ r) {m : ℕ} (hm : 2 ≤ m)
    (z : 1 ≤ log (m:ℝ)) {H : ℕ} (lo : ((m+1:ℕ):ℝ)-1 ≤ log H)
    (hi : log H ≤ (m+1:ℕ)+B*(log ((m+1:ℕ):ℝ))^r) :
    (m:ℝ) ≤ log H ∧ log H ≤ m+(1+B*2^r)*(log (m:ℝ))^r := by
  have p : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : log ((m+1:ℕ):ℝ) ≤ 2*log (m:ℝ) := by
    rw [show 2*log (m:ℝ) = log ((m:ℝ)^2) by simp [log_pow]]
    exact log_le_log (by positivity) (by push_cast; nlinarith)
  have ho : (1:ℝ) ≤ (log (m:ℝ))^r := one_le_rpow z pr
  have le := rpow_le_rpow (log_natCast_nonneg _) h pr
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith)] at le
  refine ⟨by push_cast at lo; linarith,?_⟩
  push_cast at hi le
  nlinarith only [hi,ho,mul_le_mul_of_nonneg_left le pB]
