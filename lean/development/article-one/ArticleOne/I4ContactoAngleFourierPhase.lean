import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Field.GeomSum

open Real Finset
namespace I4Contacto.Angles
noncomputable section

def circleDistance (x : ℝ) : ℝ := |x-(round x:ℤ)|

theorem circleDistance_le_half (x : ℝ) : circleDistance x ≤ 1/2 :=
  abs_sub_round x

theorem circleDistance_lt {x d : ℝ} :
    d < circleDistance x ↔ ∀ k : ℤ, d < |x-k| :=
  ⟨fun h k => h.trans_le (round_le x k), fun h => h _⟩

def phaseExp (x : ℝ) : ℂ := Complex.exp ((↑(2*π*x:ℝ):ℂ)*Complex.I)

@[simp] theorem phaseExp_zero : phaseExp 0 = 1 := by simp [phaseExp]

theorem phaseExp_add (x y : ℝ) : phaseExp (x+y) = phaseExp x * phaseExp y := by
  rw [phaseExp,phaseExp,phaseExp,← Complex.exp_add]
  push_cast
  ring_nf

theorem phaseExp_nat_mul (n : ℕ) (x : ℝ) : phaseExp (n*x) = phaseExp x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,phaseExp_add,ih,pow_succ]

@[simp] theorem phaseExp_norm (x : ℝ) : ‖phaseExp x‖ = 1 := by
  simp [phaseExp,Complex.norm_exp,Complex.mul_re]

@[simp] theorem phaseExp_int (k : ℤ) : phaseExp k = 1 := by
  unfold phaseExp
  push_cast
  rw [show (2*(π:ℂ)*k)*Complex.I = (k:ℂ)*(2*π*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem phaseExp_sub_int (x : ℝ) (k : ℤ) : phaseExp (x-k) = phaseExp x := by
  have h := phaseExp_add (x-(k:ℝ)) k
  rw [sub_add_cancel,phaseExp_int,mul_one] at h
  exact h.symm

theorem phaseExp_re (x : ℝ) : (phaseExp x).re = cos (2*π*x) := by
  rw [phaseExp,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

theorem phaseExp_conj (x : ℝ) :
    (starRingEnd ℂ) (phaseExp x) = phaseExp (-x) := by
  rw [phaseExp,← Complex.exp_conj,phaseExp]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem phaseExp_sub (x y : ℝ) :
    phaseExp (x-y) = phaseExp x * (starRingEnd ℂ) (phaseExp y) := by
  rw [sub_eq_add_neg,phaseExp_add,phaseExp_conj]

theorem phaseExp_gap (x : ℝ) : 4*circleDistance x ≤ ‖phaseExp x-1‖ := by
  let y := x-(round x:ℤ)
  have hy : |y| ≤ 1/2 := circleDistance_le_half x
  have s := Real.le_sin_mul (x:=2*|y|) (by positivity) (by linarith)
  rw [show π/2*(2*|y|)=π*|y| by ring] at s
  rw [← phaseExp_sub_int x (round x)]
  change 4*|y| ≤ ‖phaseExp y-1‖
  unfold phaseExp
  rw [mul_comm (↑(2*π*y:ℝ):ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*π*y/2=π*y by ring]
  have e : |sin (π*y)| = sin (π*|y|) := by
    rcases le_total 0 y with p|p
    · rw [abs_of_nonneg p,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg pi_pos.le p) (by
          rw [abs_of_nonneg p] at hy
          nlinarith only [mul_le_mul_of_nonneg_left hy pi_pos.le,pi_pos]))]
    rw [abs_of_nonpos p]
    have ey : π*(-y) = -(π*y) := by ring
    rw [ey,sin_neg]
    exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos pi_pos.le p)
      (by rw [abs_of_nonpos p] at hy
          nlinarith only [mul_le_mul_of_nonneg_left hy pi_pos.le,pi_pos]))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),e]
  linarith
