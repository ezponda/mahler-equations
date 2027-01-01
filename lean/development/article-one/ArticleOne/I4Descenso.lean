import ArticleIFrozen.ActiveRow
import ArticleIFrozen.DegreeIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace I4Descenso
open ArticleI.R2D1 Real
noncomputable section

/-- The two halves of signedlemma, including both endpoints. -/
structure Window (x w : ℕ) (Z A : ℕ → ℚ) : Prop where
  gap : ∀ n, x-w ≤ n → n < x → Z n = 0
  copy : ∀ h ≤ w, Z (x+h) = A h

/-- The collected coefficients may cancel. Separation is only required
for nonzero summands in each convolution. -/
theorem collect {L : Type*} [Fintype L] (x w : ℕ) (Z A : ℕ → ℚ)
    (plus minus : L → ℕ → ℚ)
    (conv : ∀ n, Z n = ∑ l, ∑ i ∈ Finset.range (n+1), plus l i * minus l (n-i))
    (low : ∀ h ≤ w, A h = ∑ l, plus l x * minus l h)
    (sep : ∀ n, x-w ≤ n → n ≤ x+w → ∀ l i, i ≤ n →
      plus l i ≠ 0 → minus l (n-i) ≠ 0 → i = x) : Window x w Z A := by
  constructor
  · intro n hn lt
    rw [conv]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    by_contra h
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    have := sep n hn (by omega) l i (by omega) a b
    omega
  · intro h hh
    rw [conv, low h hh]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_range.mpr (by omega)), Nat.add_sub_cancel_left]
    intro i hi ne
    by_contra nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    exact ne (sep (x+h) (by omega) (by omega) l i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) a b)

/-- prefixlemma, final product formula contradiction. The sum includes
the noncontracting infinite places and all finite contributions. -/
theorem prefixZero {K : Type*} [Zero K] (I : K) (w : ℕ) (C Λ rmin : ℝ)
    (pos : 0 < rmin) (hw : 3 ≤ w) (cost : 6*C*Λ ≤ rmin*w)
    (formula : I ≠ 0 → 0 ≤ C*Λ - (↑(w/2) : ℝ)*rmin) : I = 0 := by
  have third : (w : ℝ) ≤ 3 * (↑(w/2) : ℝ) := by exact_mod_cast (show w ≤ 3*(w/2) by omega)
  have wp : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  by_contra ne
  nlinarith [formula ne, mul_le_mul_of_nonneg_right third pos.le, mul_pos pos wp]

/-- λ is a common lower bound for all local decay rates.
L bounds log Q times the constants in the clearing and filter estimates. -/
theorem uniformStep {V : Type*} {x w : ℕ} {ε ε₀ C rmin L H : ℝ}
    (rate z a out : V → ℝ)
    (decay : ∀ v, rmin ≤ rate v) (pos : 0 < ε) (c : 0 ≤ C)
    (allow : 2*ε ≤ ε₀) (reserve : (2*C+1)*ε ≤ rmin/2)
    (small : H ≤ ε*w) (loss : L ≤ ε*w)
    (pref : H+L ≤ ε₀*w → (∀ v, z v ≤ exp (-rate v * (x+w : ℝ))) →
      ∀ v, a v ≤ exp (C*(H+L) - rate v*w))
    (clear : ∀ v, out v ≤ exp L * a v)
    (input : ∀ v, z v ≤ exp L * exp (-rate v * (2*x : ℝ)))
    (space : 2*w ≤ x) : ∀ v, out v ≤ exp (-rate v * ((w : ℝ)/2)) := by
  have bound : H+L ≤ 2*ε*w := by linarith
  have r := mul_le_mul_of_nonneg_right reserve (Nat.cast_nonneg w : (0:ℝ) ≤ w)
  have pa := pref (bound.trans (mul_le_mul_of_nonneg_right allow (by positivity))) (by
    intro v
    apply (input v).trans
    rw [← exp_add, exp_le_exp]
    have rv : 0 ≤ rate v := by nlinarith [decay v]
    have sp : 2*(w:ℝ) ≤ x := by exact_mod_cast space
    nlinarith [mul_le_mul_of_nonneg_left sp rv, mul_le_mul_of_nonneg_right (decay v)
      (Nat.cast_nonneg w : (0:ℝ) ≤ w), mul_nonneg (mul_nonneg c pos.le) (Nat.cast_nonneg w : (0:ℝ) ≤ w)])
  intro v
  apply ((clear v).trans (mul_le_mul_of_nonneg_left (pa v) (exp_pos L).le)).trans
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left bound c, mul_le_mul_of_nonneg_right (decay v)
    (Nat.cast_nonneg w : (0:ℝ) ≤ w)]

end
end I4Descenso
