import ArticleOne.I4DispersaActual
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {L R W D : ℝ} {p n C d H : ℕ}

theorem choosePower (hp : p.Prime) (hr : 0 < R) (size : R ≤ L) :
    ∃ n : ℕ, (↑(p^n : ℕ) : ℝ)*R ≤ L ∧ L < (↑(p^n : ℕ) : ℝ)*(R*p) := by
  obtain ⟨n,h,k⟩ := exists_nat_pow_near ((one_le_div hr).mpr size)
    (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  refine ⟨n,?_,?_⟩
  · rw [Nat.cast_pow]
    exact (le_div_iff₀ hr).mp h
  · rw [Nat.cast_pow]
    rw [pow_succ] at k
    exact ((div_lt_iff₀ hr).mp k).trans_eq (by ring)

theorem powerWidth {q P : ℝ} (hq : 0 < q) (hl : 0 < L) (hp : 0 < P)
    (upper : L < q*P) (saving : W*P^(C+1) ≤ L) :
    W < q*(1/(L/q)^C) := by
  have one : W*P^C < q := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_assoc,← pow_succ]
    exact saving.trans_lt upper
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  by_cases hw : 0 ≤ W
  · have le : L/q ≤ P := (div_le_iff₀ hq).mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le C) hw) one
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hq

theorem topCost (hh : 4*(H : ℝ) ≤ exp L) (hd : 8*(d : ℝ) ≤ exp D) (dl : D ≤ L) :
    2*((H : ℝ)+d*(exp (L-D)+1)) ≤ exp L := by
  have he := exp_le_exp.mpr dl
  have h := mul_le_mul_of_nonneg_right hd (exp_pos (L-D)).le
  rw [← exp_add,add_sub_cancel] at h
  linarith

theorem separationCost (hl : 1 ≤ L) (cost : 2*((d : ℝ)+1) ≤ L^6) :
    (L^C+1)*((d : ℝ)+1) ≤ exp (((C : ℝ)+6)*log L) := by
  have pos : 0 < L := by linarith
  have e : exp (((C : ℝ)+6)*log L) = L^C * L^6 := by
    rw [add_mul,exp_add,exp_nat_mul,exp_log pos]
    congr 1
    simpa [exp_log pos] using Real.exp_nat_mul (log L) 6
  rw [e]
  have h := one_le_pow₀ (n := C) hl
  nlinarith [mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ L^C),
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d : ℝ)+1)]
end I4Dispersa
