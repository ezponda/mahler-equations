import ArticleOne.I4BasePrice
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical

theorem logScale {N i : ℕ} {Y : ℝ} (np : 0 < N) (ni : N ≤ i)
    (yp : 1 ≤ Y) (ln : log (N:ℝ) ≤ 2*Y^4) :
    log (i+1:ℝ) ≤ 4*((i:ℝ)/N)*Y^4 := by
  let r := (i:ℝ)/N
  have p := Nat.cast_pos (α := ℝ) |>.mpr np
  have ir := Nat.cast_pos (α := ℝ) |>.mpr (np.trans_le ni)
  have r1 : 1 ≤ r := (one_le_div p).mpr (by exact_mod_cast ni)
  have u := Real.log_le_sub_one_of_pos (div_pos ir p)
  rw [Real.log_div ir.ne' p.ne'] at u
  have v := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ) < i+1 by positivity) ir)
  rw [Real.log_div (by positivity) ir.ne'] at v
  have h : ((i:ℝ)+1)/i ≤ 2 :=
    (div_le_iff₀ ir).mpr (by linarith [show (1:ℝ) ≤ i by exact_mod_cast np.trans_le ni])
  have l : (1:ℝ) ≤ Y^4 := one_le_pow₀ yp
  change _ ≤ 4*r*Y^4
  change log i - log N ≤ r - 1 at u
  nlinarith only [h,u,v,ln,r1,l,mul_le_mul_of_nonneg_right r1 (zero_le_one.trans l),
    mul_le_mul_of_nonneg_left l (zero_le_one.trans r1)]

theorem overScale {H R q i : ℕ} {C Y r : ℝ} (cp : 0 ≤ C) (yp : 1 ≤ Y) (rp : 1 ≤ r)
    (cy : C ≤ Y) (ly : (log 2)⁻¹ ≤ Y) (ry : (R:ℝ) ≤ Y) (qy : (q:ℝ) ≤ Y)
    (hi : H ≤ i) (li : log (i+1:ℝ) ≤ 4*r*Y^4) :
    overhead C H R q i ≤ 20*r*Y^7 := by
  have y := zero_lt_one.trans_le yp
  have p := zero_lt_one.trans_le rp
  have le (n : ℕ) : 0 ≤ log (n+1:ℝ) := log_nonneg (by simp)
  have u : (depth i:ℝ) ≤ 6*r*Y^5 := by
    have a := (Nat.ceil_lt_add_one (div_nonneg (le i) (show 0 ≤ log 2 by positivity))).le
    rw [div_eq_mul_inv] at a
    have b := mul_le_mul li ly (show (0:ℝ) ≤ (log 2)⁻¹ by positivity) (by positivity)
    have h : 1 ≤ r*Y^5 := one_le_mul_of_one_le_of_one_le rp (one_le_pow₀ yp)
    rw [depth,Nat.cast_succ,div_eq_mul_inv]
    linarith only [a,b,h]
  have v : log (H+1:ℝ) ≤ 4*r*Y^4 :=
    (log_le_log (by positivity) (by gcongr)).trans li
  have z : log (q+1:ℝ) ≤ Y := by
    linarith only [qy,log_le_sub_one_of_pos (show (0:ℝ)<q+1 by positivity)]
  have l (k : ℕ) (h : k ≤ 7) : r * Y^k ≤ r * Y^7 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ yp h) p.le
  have j : Y^2 ≤ r*Y^7 := (le_mul_of_one_le_left (by positivity) rp).trans (l _ (by decide))
  unfold overhead
  calc
    _ ≤ Y*(6*r*Y^5*Y + 4*r*Y^4) + (4*r*Y^4+Y*Y) := by
      exact add_le_add (mul_le_mul qy (add_le_add (mul_le_mul u cy cp (by positivity)) li)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) cp) (le i)) y.le)
        (add_le_add v (mul_le_mul ry z (le q) y.le))
    _ ≤ _ := by linarith only [l 5 (by decide),l 4 (by decide),j,show 0 ≤ r*Y^7 by positivity]
end I4Base.First
