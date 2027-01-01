import ArticleOne.BDetect
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
noncomputable section
namespace I6B
open MvPolynomial
variable {R I : Type} [CommRing R] [IsDomain R] [Fintype I]

def move (v : I → R) := bind₁ (fun i => X i + C (v i))
def linearPart (v : I → R) (P : MvPolynomial I R) :=
  ∑ i, C (v i) * pderiv i P

theorem linear_mul (v : I → R) (P : MvPolynomial I R) (j : I) :
    linearPart v (P * X j) = linearPart v P * X j + C (v j) * P := by
  classical
  unfold linearPart
  simp only [pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    rw [pderiv_X_of_ne ne.symm,mul_zero,mul_zero]
  · simp

omit [IsDomain R] in
theorem linear_vanish (v : I → R) (P : MvPolynomial I R) (m : I →₀ ℕ)
    (h : P.totalDegree ≤ Finsupp.degree m) : (linearPart v P).coeff m = 0 := by
  rw [linearPart,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul,coeff_pderiv,coeff_eq_zero_of_totalDegree_lt,zero_mul,mul_zero]
  rw [← Finsupp.degree_apply,map_add,Finsupp.degree_single]
  omega

def rem1 (v : I → R) (P : MvPolynomial I R) := move v P - P - linearPart v P

theorem rem_mono (v : I → R) (s : I →₀ ℕ) (a : R) :
    ∀ m : I →₀ ℕ, (monomial s a).totalDegree ≤ Finsupp.degree m + 1 →
      (rem1 v (monomial s a)).coeff m = 0 := by
  classical
  apply induction_on_monomial (motive := fun P : MvPolynomial I R =>
    ∀ m : I →₀ ℕ, P.totalDegree ≤ Finsupp.degree m + 1 → (rem1 v P).coeff m = 0)
  · intro a m _
    simp [rem1,move,linearPart]
  intro P j ih m h
  by_cases z : P = 0
  · simp [z,rem1,linearPart]
  rw [totalDegree_mul_of_isDomain z (X_ne_zero _),totalDegree_X] at h
  have E : rem1 v (P * X j) = rem1 v P * X j + C (v j) * (rem1 v P + linearPart v P) := by
    unfold rem1 move
    rw [linear_mul,map_mul,bind₁_X_right]
    ring
  have l := Nat.le_of_succ_le_succ h
  rw [E]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul]
  rw [ih m (by omega),linear_vanish v P m l,
    zero_add,mul_zero,add_zero,coeff_mul_X']
  split
  · rename_i hj
    apply ih
    have d : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
    have L := congrArg Finsupp.degree (tsub_add_cancel_of_le d)
    rw [map_add,Finsupp.degree_single] at L
    exact l.trans L.ge
  · rfl

theorem taylor_coeff (v : I → R) (P : MvPolynomial I R) (m : I →₀ ℕ)
    (h : P.totalDegree ≤ Finsupp.degree m + 1) :
    (move v P).coeff m = P.coeff m + (linearPart v P).coeff m := by
  have E : (rem1 v P).coeff m = 0 := by
    have sum : rem1 v P = ∑ s ∈ P.support, rem1 v (monomial s (P.coeff s)) := by
      conv => lhs; rw [P.as_sum]
      simp only [rem1,linearPart,map_sum,Finset.sum_sub_distrib,Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
    rw [sum,coeff_sum]
    apply Finset.sum_eq_zero
    intro s hs
    apply rem_mono
    apply le_trans _ h
    rw [totalDegree_monomial s (mem_support_iff.mp hs)]
    exact le_totalDegree hs
  rw [rem1,coeff_sub,coeff_sub,sub_eq_zero,sub_eq_iff_eq_add'] at E
  exact E
end I6B
