import ArticleOne.I4ContactoAngleTests
import Mathlib.LinearAlgebra.Matrix.Adjugate
open Real Finset Matrix
open scoped Classical
namespace I4Contacto.Angles

theorem noResonance {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (j : ι) (x : ι → ℝ) {H : ℕ} {ε B δ : ℝ} (adm : admissible H ε (x j))
    (nz : A.det ≠ 0) (cap : A.det.natAbs ≤ H)
    (minor : ∀ i, |(A.adjugate j i:ℝ)| ≤ B) (pd : 0 ≤ δ)
    (budget : Fintype.card ι*(B*δ) ≤ ε) (k : ι → ℤ)
    (approx : ∀ i, |(∑ u, (A i u:ℝ)*x u)-k i| ≤ δ) : False := by
  let z : ℤ := ∑ i, A.adjugate j i*k i
  have identity : ∑ i, (A.adjugate j i:ℝ)*((∑ u, (A i u:ℝ)*x u)-k i) =
      (A.det:ℝ)*x j-z := by
    simp only [z,mul_sub,sum_sub_distrib,Int.cast_sum,Int.cast_mul]
    congr 1
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    have h (u : ι) : ∑ i, (A.adjugate j i:ℝ)*(A i u:ℝ) = ((A.det • (1 : Matrix ι ι ℤ)) j u:ℝ) := by
      rw [← adjugate_mul A,Matrix.mul_apply,Int.cast_sum]
      simp only [Int.cast_mul]
    simp_rw [← sum_mul,h]
    simp [Matrix.one_apply,ite_mul]
  have small : |(A.det:ℝ)*x j-z| ≤ ε := by
    rw [← identity]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => B*δ) ?_).trans ?_)
    · intro i _
      rw [abs_mul]
      exact mul_le_mul (minor i) (approx i) (abs_nonneg _) ((abs_nonneg _).trans (minor i))
    simpa using budget
  have h := adm _ (Int.natAbs_pos.mpr nz) cap
  rcases le_total 0 A.det with p|p
  · specialize h z
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg p] at h
    exact h.not_ge small
  specialize h (-z)
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos p,Int.cast_neg,Int.cast_neg,neg_mul,
    neg_sub_neg,abs_sub_comm] at h
  exact h.not_ge small
