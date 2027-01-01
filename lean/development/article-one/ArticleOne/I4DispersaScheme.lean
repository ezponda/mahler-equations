import ArticleOne.I4BaseModuli
import ArticleOne.I4DispersaLogGap
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real Filter
open I4Base.Moduli
variable {S : Alphabet} {p₀ : ℕ}

def input (H : ℕ) := (log (H : ℝ))^2

theorem inputTop : Tendsto input atTop atTop := by
  exact (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

structure Scheme (S : Alphabet) (p₀ : ℕ) where
  m : ℕ → ℕ
  good : ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, I4Base.Moduli.Good S p₀ (input H) ε (m H)
  grow : Tendsto (fun H => (m H : ℝ)) atTop atTop
  rate : Tendsto (fun H => I4Base.Moduli.ratio (m H)) atTop (nhds 0)

theorem scheme (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S) :
    Nonempty (Scheme S p₀) := by
  obtain ⟨f,g,h⟩ := I4Base.Moduli.uniform hs hp out
  refine ⟨⟨fun H => f (input H),fun ε e => inputTop.eventually (g ε e),?_,h.comp inputTop⟩⟩
  apply tendsto_atTop_mono' _ _ inputTop
  filter_upwards [inputTop.eventually (g 1 zero_lt_one)] with H hH
  exact hH.lower

theorem Scheme.residues (s : Scheme S p₀) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H in atTop, (∀ i : S, (i.val : ZMod (s.m H))^period (s.m H) = 1) ∧
      ∃ R : Finset (ZMod (s.m H)), (R.card : ℝ) ≤ (s.m H : ℝ)^(ε*S.card) ∧
        ∀ n : ℕ, Smooth S n → (n : ZMod (s.m H)) ∈ R := by
  filter_upwards [s.good ε he] with H h
  obtain ⟨R,size,all⟩ := residues_smooth h.residues
  refine ⟨h.pow,R,?_,all⟩
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact le_trans (by exact_mod_cast size : (R.card : ℝ) ≤ (period (s.m H) : ℝ)^S.card)
    (pow_le_pow_left₀ (by positivity) h.small _)
theorem Scheme.below (s : Scheme S p₀) {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ H in atTop, 4*(s.m H : ℝ)^a ≤ log (H : ℝ) := by
  have grow := (tendsto_rpow_atTop (show 0 < 1-(a+a) by linarith)).comp s.grow
  filter_upwards [s.good 1 zero_lt_one,grow.eventually (eventually_ge_atTop (16*p₀ : ℝ)),
    eventually_ge_atTop (1:ℕ)] with H good h hH
  let m := (s.m H : ℝ)
  have mp : 0 < m := by unfold m; exact_mod_cast good.pos
  have up : m < p₀*(log H)^2 := good.upper
  have e : (16*p₀ : ℝ) ≤ m^(1-(a+a)) := h
  have bound : 16*p₀*(m^a*m^a) ≤ m := by
    rw [← Real.rpow_add mp]
    apply le_trans (mul_le_mul_of_nonneg_right e (by positivity))
    rw [← Real.rpow_add mp,sub_add_cancel,Real.rpow_one]
  have sq : (4*m^a)^2 ≤ (log H)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < p₀ from
      pos_of_mul_pos_left (mp.trans up) (sq_nonneg _))
    nlinarith only [bound,up]
  change 4*m^a ≤ log H
  nlinarith [Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)]
end I4Dispersa
