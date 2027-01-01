import ArticleOne.I4ContactoAngleBoundary
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
variable {p q H : ℕ} {P L x y : ℝ}

theorem rightOfZero (A : Atlas p q H P L) (hq : 1 < q)
    (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L) (pp : 0 ≤ P)
    (i : ℝ) (hi : i ∈ A.s) (r : region (A.w i) P L x y) : 0 < x := by
  let w := A.w i
  have b : w.b ≤ H^2 := A.size i hi
  have h : 2*H^2 < q^w.j := A.high i hi
  have ne : w.a - (w.b:ℤ) ≠ 0 := by
    intro e
    apply A.notOne i hi
    rw [← A.eq i hi]
    change ratio w = 1
    have bw := w.pos
    rw [ratio,sub_eq_zero.mp e,Int.cast_natCast,div_self (by positivity)]
  have low := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr w.dq)
  simp only [Int.natAbs_natCast] at low
  have u := Int.natAbs_sub_le w.a w.b
  simp only [Int.natAbs_natCast] at u
  have a : (q:ℝ)^w.j ≤ 2*|(w.a:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (show q^w.j ≤ 2*w.a.natAbs by omega)
  have hb : (w.b:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast b
  have bw := w.pos
  have bp : (0:ℝ) < w.b := by positivity
  have e : 1 ≤ exp P := one_le_exp_iff.mpr pp
  have l : 2*exp P*w.b < L := by
    refine lt_of_le_of_lt ?_ gap
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith)
      (by nlinarith [show (1:ℝ) ≤ w.b by exact_mod_cast bw]) bp.le (by positivity)) (by norm_num)
  have c := r.2.2
  change |ratio w| * L ≤ exp (x+y) at c
  rw [ratio,abs_div,abs_of_pos bp,div_mul_eq_mul_div,div_le_iff₀ bp] at c
  have pq : 0 < (q:ℝ)^w.j := by exact_mod_cast pow_pos (by omega : 0 < q) w.j
  by_contra! no
  have m := exp_le_exp.mpr (show x+y ≤ w.j*log q+P by linarith [show y ≤ w.j*log q+P from r.2.1])
  rw [exp_add _ P,exp_nat_mul,exp_log (by exact_mod_cast (show 0 < q by omega))] at m
  nlinarith only [c,mul_le_mul_of_nonneg_right m bp.le,
    mul_lt_mul_of_pos_left l (show 0 < |(w.a:ℝ)| by linarith),
    mul_le_mul_of_nonneg_right a (mul_pos (exp_pos P) bp).le]
