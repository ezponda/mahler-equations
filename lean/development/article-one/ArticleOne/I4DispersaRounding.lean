import ArticleOne.I4DispersaMinor
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {S : Alphabet} {U L D : ℝ} {H p n b J d : ℕ}

theorem cutoffFloor (L : ℝ) : Cutoff L (⌊exp L⌋₊+1) := by
  intro i hi
  rw [Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos L).le,Real.log_le_iff_le_exp
    (by exact_mod_cast hi)]

theorem floorTop (h : 2*((H : ℝ)+d*(exp (L-D)+1)) ≤ exp L) :
    H+d*⌈exp (L-D)⌉₊ ≤ ⌊exp L⌋₊/2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.le_floor_iff (exp_pos L).le]
  push_cast
  have le := (Nat.ceil_lt_add_one (exp_pos (L-D)).le).le
  nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg d (α := ℝ))]

theorem floorSep {A : ℝ} (ha : 1 ≤ A) (h : (A+1)*(d+1) ≤ exp D) :
    1 ≤ ⌈A⌉₊ ∧ ⌈A⌉₊*(d+1) ≤ ⌊exp D⌋₊ := by
  constructor
  · have := Nat.le_ceil A
    exact_mod_cast ha.trans this
  · rw [Nat.le_floor_iff (exp_pos D).le]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ A)).le (by positivity)) h

theorem floorGap {x y : ℕ} {A : ℝ} (ha : 0 < A) (lt : y < x)
    (h : (x : ℝ)/A ≤ (x : ℝ)-y) : x ≤ ⌈A⌉₊*(x-y) := by
  have le := (div_le_iff₀ ha).mp h
  have cast : (y : ℝ) ≤ x := by exact_mod_cast lt.le
  have bound := le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil A) (sub_nonneg.mpr cast))
  rw [mul_comm,← Nat.cast_sub lt.le] at bound
  exact_mod_cast bound

theorem widthsFloor (s : Scale S (⌊exp L⌋₊+1) p n b J U L) (hh : 0 < H)
    (hd : 0 ≤ D) (T δ : ℝ) (lt : L ≤ (↑(p^n : ℕ) : ℝ)*T)
    (gap : ∀ a z, weight (primes S) a ≤ T → weight (primes S) z ≤ T → a ≠ z →
      δ ≤ |weight (primes S) a - weight (primes S) z|)
    (lo : Real.log H-U+D < (↑(p^n : ℕ) : ℝ)*δ)
    (mid : 2*D < (↑(p^n : ℕ) : ℝ)*δ) :
    Nonempty (Widths s H ⌊exp D⌋₊ ⌈exp (L-D)⌉₊) := by
  have hc : 0 < ⌊exp D⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr hd)
  have he : 0 < ⌈exp (L-D)⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  have lc := (Real.log_le_iff_le_exp (show 0 < (⌊exp D⌋₊ : ℝ) by positivity)).mpr
    (Nat.floor_le (exp_pos D).le)
  have le := (Real.le_log_iff_exp_le (show 0 < (⌈exp (L-D)⌉₊ : ℝ) by positivity)).mpr
    (Nat.le_ceil _)
  refine ⟨⟨T,δ,lt,gap,hc,he,?_,by linarith,by linarith⟩⟩
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith
end I4Dispersa
