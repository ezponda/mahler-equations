import ArticleOne.I4BaseEnvelope
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical
variable {S : Alphabet} {p₀ : ℕ} {δ : ℝ}

def limit (H m : ℕ) (δ : ℝ) := ⌊exp (upperCut H m δ)⌋₊

theorem squareBelow (s : Scheme S p₀) :
    ∀ᶠ H in atTop, (s.m H)^2 ≤ H := by
  have b := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).def one_pos
  filter_upwards [s.grow.eventually b,s.grow.eventually (eventually_ge_atTop 1),
    s.below (by norm_num : (1:ℝ)/4 < 1/2),eventually_ge_atTop 1] with H h m l p
  have mp := zero_lt_one.trans_le m
  rw [Real.norm_of_nonneg (log_nonneg m),one_mul,Real.norm_of_nonneg (rpow_nonneg mp.le _)] at h
  have e : ((s.m H:ℝ)^2) ≤ H := by
    rw [← Real.log_le_log_iff (by positivity) (show (0:ℝ) < H by exact_mod_cast p),
      log_pow,Nat.cast_ofNat]
    linarith [log_nonneg m]
  exact_mod_cast e

theorem limitBounds {H m : ℕ} (p : Limits H m 1 δ) :
    H ≤ limit H m δ ∧ log (limit H m δ:ℝ) ≤ 2*((m:ℝ)^(1/8:ℝ))^4 := by
  have le : H ≤ limit H m δ := by
    apply Nat.le_floor
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.hh)]
    exact le_add_of_nonneg_right (rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨le,?_⟩
  have l := Real.log_le_log (Nat.cast_pos.mpr (p.hh.trans_le le))
    (Nat.floor_le (exp_pos (upperCut H m δ)).le)
  rw [log_exp] at l
  rw [← rpow_mul_natCast (Nat.cast_nonneg _),show (1/8:ℝ)*(↑(4:ℕ):ℝ) = 1/2 by norm_num]
  exact l.trans p.upper

theorem priceScale (s : Scheme S p₀) (dp : 0 < δ) {C η : ℝ} (cp : 0 ≤ C) (ep : 0 < η)
    {r q : ℕ → ℕ} (rs : Subpower s.m r) (qs : Subpower s.m q) :
    ∀ᶠ H in atTop, let N := limit H (s.m H) δ;
      ∀ R ≤ r H, ∀ u ≤ q H, ∀ i ≥ N,
        overhead C H R u i ≤ η*(s.m H)*(i:ℝ)/N := by
  have a := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp s.grow
  filter_upwards [s.limits 1 dp,rs (1/8) (by norm_num),qs (1/8) (by norm_num),
    a.eventually (eventually_ge_atTop 1),a.eventually (eventually_ge_atTop C),
    a.eventually (eventually_ge_atTop (log 2)⁻¹),a.eventually (eventually_ge_atTop (20/η))]
    with H l rH qH yp cy ly ey
  intro N R hr u hu i hi
  let Y := (s.m H:ℝ)^(1/8:ℝ)
  change 1 ≤ Y at yp
  obtain ⟨h,n⟩ := limitBounds l
  have p := l.hh.trans_le h
  have rp : 1 ≤ (i:ℝ)/N := (one_le_div (Nat.cast_pos.mpr p)).mpr (by exact_mod_cast hi)
  have f := logScale p hi (Y := Y) yp n
  apply (overScale cp yp rp cy ly ((Nat.cast_le.mpr hr).trans rH)
    ((Nat.cast_le.mpr hu).trans qH) (h.trans hi) f).trans
  have g : Y^8 = (s.m H:ℝ) := by
    unfold Y
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have v : 20 ≤ Y*η := (div_le_iff₀ ep).mp ey
  rw [← g,mul_div_assoc]
  have z : 0 ≤ Y := zero_le_one.trans yp
  linarith only [mul_le_mul_of_nonneg_right v
    (show 0 ≤ ((i:ℝ)/N)*Y^7 by positivity)]
end I4Base.First
