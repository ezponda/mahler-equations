import ArticleOne.BLine
import Mathlib.Algebra.Group.ForwardDiff
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {D : ℕ}

theorem line_diff (P : MvPolynomial S K) (h : P.totalDegree ≤ D)
    (v : S → ℕ) (g : S) (s l : ℕ) :
    ∑ k ∈ Finset.range (D+1+1), ((-1 : ℤ) ^ (D+1-k) * (D+1).choose k) •
      MvPolynomial.eval (fun i => (Function.update v g (s+l*k) i : K)) P = 0 := by
  let A : Polynomial K := Polynomial.C (s : K) + Polynomial.C (l : K) * Polynomial.X
  have ha : A.natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le _ _ |>.trans (max_le
      (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have deg : ((line P v g).comp A).natDegree < D+1 := by
    rw [Polynomial.natDegree_comp]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul ((line_deg P v g).trans h) ha).trans (by simp))
  have z := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg) (0 : K)
  rw [fwdDiff_iter_eq_sum_shift,Pi.zero_apply] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro k _
  rw [← line_eval,Polynomial.eval_comp]
  simp [A]
end I6B
