import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaCollision
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

open I4Base.Reduction
variable {H m D : ℕ} [NeZero m] {α : K} {C : ℝ}

open ArticleI Asymptotics Filter
variable {S : Alphabet} {p₀ : ℕ}

theorem mLittle (s : Scheme S p₀) :
    (fun H => (s.m H:ℝ)) =o[atTop] (fun H => (H:ℝ)) := by
  apply IsBigO.trans_isLittleO _ ((Real.isLittleO_pow_log_id_atTop (n:=2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply IsBigO.of_bound (p₀:ℝ)
  filter_upwards [s.good 1 one_pos] with H g
  change ‖(s.m H:ℝ)‖ ≤ (p₀:ℝ)*‖(log H)^2‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact g.upper.le

theorem upperM {A : ℝ} (s : Scheme S p₀) (t u : ℕ) (a : 0 ≤ A) :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun H => (H:ℝ)) ∧ ∀ H R,
      R ≤ t * I4Base.Moduli.period (s.m H) ^ S.card →
      log ((M R (degree A u R):ℝ)+1) ≤ f H := by
  let f (H : ℕ) := ((before S t A u (s.m H):ℝ)+cost S (s.m H) t+1)
  have tf : Tiny s.m f := (Tiny.add (beforeSmall s t a u) (s.costSmall t) (growNat s)).add
    (tinyConst (growNat s) 1) (growNat s)
  refine ⟨_,(tinyLittle s tf (fun H => by unfold f; positivity)).const_mul_left (log 2),?_⟩
  intro H R r
  let n := degree A u R
  have g : n ≤ before S t A u (s.m H) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (by positivity))
  have b : R ≤ cost S (s.m H) t := r.trans (by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
  have q : M R n + 1 ≤ 2^(n+R+1) := by
    rw [pow_succ]
    have z := Nat.choose_le_two_pow (n+R) R
    have := show 0 < 2^(n+R) by positivity
    unfold M
    omega
  apply (Real.log_le_log (by positivity)
    (show (M R (degree A u R):ℝ)+1 ≤ (2:ℝ)^(n+R+1) by exact_mod_cast q)).trans
  rw [Real.log_pow,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (log_nonneg (by norm_num))
  unfold f
  exact_mod_cast Nat.add_le_add_right (Nat.add_le_add g b) 1

theorem idxLog {f : ℝ} (H m N : ℕ) (hp : 1 ≤ H) (b : log ((N:ℝ)+1) ≤ f) :
    log ((N:ℝ)*(H/m:ℕ)+1) ≤ f+log H := by
  have p : (1:ℝ) ≤ H := by exact_mod_cast hp
  have q : ((H/m:ℕ):ℝ) ≤ H := by exact_mod_cast Nat.div_le_self H m
  apply (Real.log_le_log (by positivity) (show (N:ℝ)*(H/m:ℕ)+1 ≤ (N+1:ℝ)*H by
    nlinarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) N)])).trans
  rw [Real.log_mul (by positivity) (by linarith)]
  linarith
end Boxes
end I4Dispersa
