import ArticleOne.BLatBound
noncomputable section
namespace I6B
open ArticleI Polynomial
open scoped Classical
variable {m H : ℕ} {α : K}

def reducedPoly (m H : ℕ) (α : K) (f : Polynomial K) :=
  ∑ n ∈ Finset.range (H+1), C (f.coeff n * α^(n/m)) * X^(n%m)

theorem reduced_eq (hm : 0 < m) (ha : α ≠ 0) (f : Polynomial K) (h : f.natDegree ≤ H) :
    f %ₘ (X^m-C α) = reducedPoly m H α f := by
  apply sub_eq_zero.mp
  apply root_test hm ha
  · apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · have hlt := natDegree_modByMonic_lt f (monic_X_pow_sub_C α hm.ne')
      simpa using hlt (by intro eq; have h := congrArg Polynomial.natDegree eq; simp [hm.ne'] at h)
    apply natDegree_sum_le_of_forall_le (n := m-1) _ _ _ |>.trans_lt (by omega)
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_pred_of_lt (Nat.mod_lt i hm))
  intro r hr
  rw [eval_sub,modByMonic_eq_sub_mul_div]
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,hr,sub_self,zero_mul,sub_zero]
  rw [sub_eq_zero,reducedPoly,eval_finsetSum]
  have E : f = ∑ n ∈ Finset.range (H+1), C (f.coeff n)*X^n := by
    ext n
    rw [finsetSum_coeff]
    by_cases hn : n < H+1
    · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
      · simp
      intro i _ ne
      simp [Ne.symm ne]
    rw [coeff_eq_zero_of_natDegree_lt (by omega),Finset.sum_eq_zero]
    intro i hi
    simp [show n ≠ i by have := Finset.mem_range.mp hi; omega]
  conv => lhs; rw [E,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul,eval_C,eval_pow,eval_X,← hr,← pow_mul,mul_assoc,← pow_add,
    Nat.div_add_mod]

theorem reduced_bound (L : Lattice α) (hm : 0 < m) (ha : α ≠ 0) (f : Polynomial K)
    (h : f.natDegree ≤ H) {U : ℕ} (b : ∀ i, L.bounded U (f.coeff i)) (n : ℕ) :
    L.bounded ((H+1)*(L.cost^(H/m)*U))
      ((L.b : K)^(H/m) * (f %ₘ (X^m-C α)).coeff n) := by
  rw [reduced_eq hm ha f h,reducedPoly,finsetSum_coeff,Finset.mul_sum]
  nth_rw 1 [← Finset.card_range (H+1)]
  apply L.sum
  intro i hi
  rw [coeff_C_mul_X_pow]
  split
  · exact L.clear_power (b i) (Nat.div_le_div_right (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [mul_zero]; exact L.zero
end I6B
