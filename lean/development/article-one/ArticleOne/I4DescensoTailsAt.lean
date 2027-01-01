import ArticleOne.I4DescensoAnalytic
namespace I4Descenso
open Real Finset Filter
open PowerSeries (coeff)
noncomputable section
variable {E : Type*} [NormedField E] [CharZero E] [CompleteSpace E] {α : E}
  {k x w : ℕ} {B : ℝ} {Z A : PS}

def headAt (α : E) (Z : PS) (x w : ℕ) := ∑ n ∈ range (x-w), termAt α Z n

theorem CoeffAt.error {Z : PS} (h : CoeffAt E Z B k) (bp : 0 ≤ B)
    (rp : 0 < ‖α‖) (lt : ‖α‖ < 1) (l : ℕ) :
    ‖valueAt α Z - ∑ n ∈ range l, termAt α Z n‖ ≤
      B*(1+l:ℝ)^k*‖α‖^l*tailFactor ‖α‖ k := by
  have sm := (h.summable bp rp lt).of_norm
  rw [valueAt,← sm.sum_add_tsum_nat_add l,add_sub_cancel_left]
  simpa only [add_comm l] using (shiftBound h bp rp lt l).2

omit [CompleteSpace E] [CharZero E] in
theorem windowHead (copy : Copies x w Z A) (α : E) :
    ∑ n ∈ range (x+w), termAt α Z n =
      headAt α Z x w + α^x * ∑ j ∈ range w, termAt α A j := by
  rw [sum_range_add,← sum_range_add_sum_Ico _ (Nat.sub_le x w),mul_sum]
  have gap : ∑ n ∈ Ico (x-w) x, termAt α Z n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have z := copy.gap n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
    change coeff n Z = 0 at z
    simp [termAt,z]
  rw [gap,add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  have eq := copy.copy j (mem_range.mp hj).le
  change coeff (x+j) Z = coeff j A at eq
  rw [termAt,termAt,eq,pow_add]
  ring

theorem localTail (copy : Copies x w Z A) (hz : CoeffAt E Z B k) (ha : CoeffAt E A B k)
    (bp : 0 ≤ B) (rp : 0 < ‖α‖) (lt : ‖α‖ < 1)
    (small : ‖valueAt α Z‖ ≤ ‖α‖^(x+w)) :
    ‖headAt α Z x w + α^x * valueAt α A‖ ≤
      (1+B*((1+(x:ℝ)+w)^k+(1+w:ℝ)^k)*tailFactor ‖α‖ k)*‖α‖^(x+w) := by
  let U := valueAt α Z - ∑ n ∈ range (x+w), termAt α Z n
  let V := valueAt α A - ∑ n ∈ range w, termAt α A n
  have eq : headAt α Z x w + α^x*valueAt α A = valueAt α Z - U + α^x*V := by
    unfold U V
    rw [windowHead copy]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add small (hz.error bp rp lt (x+w))))
    (mul_le_mul_of_nonneg_left (ha.error bp rp lt w) (pow_nonneg rp.le x))).trans_eq ?_
  rw [Nat.cast_add,pow_add]
  ring
end
end I4Descenso
