import ArticleOne.I4BaseModuli
import ArticleOne.I4DispersaScheme
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real Filter
variable {S : Alphabet} {p₀ : ℕ} {δ : ℝ}

def lowerCut (H m : ℕ) := log H - (m : ℝ)^(1/10 : ℝ)
def upperCut (H m : ℕ) (δ : ℝ) := log H + (m : ℝ)^(1/2-δ/2)

structure Limits (H m C : ℕ) (δ : ℝ) : Prop where
  hh : 0 < H
  hm : (1:ℝ) ≤ m
  scale : (m : ℝ)^(9/20 : ℝ) ≤ upperCut H m δ
  upper : upperCut H m δ ≤ 2*(m : ℝ)^(1/2 : ℝ)
  half : upperCut H m δ ≤ 2*lowerCut H m
  starBound : star C (upperCut H m δ) ≤ (m : ℝ)^(1/10 : ℝ)

theorem starEventually (C : ℕ) :
    ∀ᶠ m : ℝ in atTop, star C m ≤ m^(1/10 : ℝ) := by
  have pos : 0 < (C : ℝ)+6 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10)).def
    (inv_pos.mpr pos),eventually_ge_atTop (1:ℝ)] with m h hm
  have mp : 0 < m := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hm),
    abs_of_pos (Real.rpow_pos_of_pos mp (1/10 : ℝ))] at h
  rw [inv_mul_eq_div,le_div_iff₀ pos,mul_comm] at h
  exact h

theorem Scheme.limits (s : Scheme S p₀) (C : ℕ) (hδ : 0 < δ) :
    ∀ᶠ H in atTop, Limits H (s.m H) C δ := by
  filter_upwards [s.good 1 zero_lt_one,s.below (by norm_num : (9:ℝ)/20 < 1/2),
    s.below (by norm_num : (1:ℝ)/10 < 1/2),
    s.below (by linarith : 1/2-δ/2 < 1/2),
    s.grow.eventually (eventually_ge_atTop (4:ℝ)),s.grow.eventually (starEventually C),
    eventually_ge_atTop (1:ℕ)] with H good h1 h2 h3 hm hs hH
  let m := (s.m H : ℝ)
  change 4 ≤ m at hm
  have pos : 0 < m := by linarith
  have hlog : 0 ≤ log H := log_nonneg (by exact_mod_cast hH)
  have sq : (m^(1/2 : ℝ))^2 = m := by
    rw [← Real.rpow_mul_natCast pos.le]
    norm_num
  have root : 0 ≤ m^(1/2 : ℝ) := by positivity
  have lower : (log H)^2 ≤ m := good.lower
  have le : log H ≤ m^(1/2 : ℝ) := by nlinarith
  have up : upperCut H (s.m H) δ ≤ 2*m^(1/2 : ℝ) := by
    unfold upperCut
    change 4*m^(1/2-δ/2) ≤ log H at h3
    change log H + m^(1/2-δ/2) ≤ _
    linarith
  have small : upperCut H (s.m H) δ ≤ m := by nlinarith
  have scale : m^(9/20 : ℝ) ≤ upperCut H (s.m H) δ := by
    unfold upperCut
    change 4*m^(9/20 : ℝ) ≤ log H at h1
    change _ ≤ log H + m^(1/2-δ/2)
    linarith [Real.rpow_pos_of_pos pos (1/2-δ/2)]
  refine ⟨hH,by change 1 ≤ m; linarith,scale,up,?_,?_⟩
  · unfold upperCut lowerCut
    linarith only [h2,h3,hlog]
  · apply le_trans _ hs
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      ((Real.rpow_pos_of_pos pos _).trans_le scale) small) (by positivity)
end I4Dispersa
