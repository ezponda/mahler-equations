import ArticleOne.BValue
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {J : Type} {m : ℕ} {α r : K}

def residue (m : ℕ) (α : K) (P : MvPolynomial J (Polynomial K)) :=
  ∑ s ∈ P.support, monomial s ((P.coeff s) %ₘ (Polynomial.X^m - Polynomial.C α))

theorem residue_eval (hr : r^m = α) (P : MvPolynomial J (Polynomial K)) :
    fiber r (residue m α P) = fiber r P := by
  have E (f : Polynomial K) :
      Polynomial.eval r (f %ₘ (Polynomial.X^m - Polynomial.C α)) = Polynomial.eval r f := by
    rw [Polynomial.modByMonic_eq_sub_mul_div]
    simp [hr]
  have H := congrArg (fiber r) P.as_sum
  rw [residue,H,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [fiber,map_monomial,E]

theorem residue_short (hm : 0 < m) (P : MvPolynomial J (Polynomial K)) (s : J →₀ ℕ) :
    ((residue m α P).coeff s).natDegree < m := by
  rw [residue,coeff_sum]
  by_cases h : s ∈ P.support
  · rw [Finset.sum_eq_single_of_mem s h,coeff_monomial,ite_eq_left rfl]
    · have hlt := Polynomial.natDegree_modByMonic_lt (P.coeff s)
        (Polynomial.monic_X_pow_sub_C α hm.ne')
      simpa using hlt (by intro eq; have h := congrArg Polynomial.natDegree eq; simp [hm.ne'] at h)
    intro t _ ne
    simp [coeff_monomial,ne]
  rw [Finset.sum_eq_zero]
  · simpa using hm
  intro t ht
  have ne : t ≠ s := by rintro rfl; contradiction
  simp [coeff_monomial,ne]

def joint (m : ℕ) (α q : K) (U W V : MvPolynomial J (Polynomial K)) :=
  residue m α (C (Polynomial.C q)*U - W*V)

theorem joint_eq (hr : r^m = α) (q : K) (U U' W V V' : MvPolynomial J (Polynomial K))
    (eq : joint m α q U W V = joint m α q U' W V') :
    C q * fiber r (U-U') = fiber r (W*(V-V')) := by
  have E := congrArg (fiber r) eq
  simp only [joint,residue_eval hr,map_sub,map_mul] at E
  have H : fiber (J := J) r (C (Polynomial.C q)) = C q := by simp [fiber]
  rw [H] at E
  rw [map_sub,map_mul (fiber r),map_sub,mul_sub,mul_sub]
  linear_combination E
end I6B
