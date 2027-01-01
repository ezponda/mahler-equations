import Exact.FixedFreedom

/-! Transporting qualitative independence to the original test ring. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {I : Type} [Fintype I] {p : ℕ}

def toGerm (P : Form I) : GermPoly I :=
  ∑ a ∈ P.support, monomial a.some (P.coeff a • (PowerSeries.X ^ a none : Series))

omit [Fintype I] in
theorem germRegular (P : Form I) : regularPoly (toGerm P) := by
  intro m
  rw [toGerm,coeff_sum]
  apply rational.sum_mem
  intro a _
  rw [coeff_monomial]
  split
  · exact rational.smul_mem _ (by simpa using polyRational (Polynomial.X ^ a none))
  exact rational.zero_mem

omit [Fintype I] in
theorem germNonzero {P : Form I} (ne : P ≠ 0) : toGerm P ≠ 0 := by
  obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr ne
  intro h
  have t := congrArg (fun Q => PowerSeries.coeff (a none) (AddMonoidAlgebra.coeff Q a.some)) h
  simp only [toGerm,coeff_sum,map_sum,MvPolynomial.coeff_zero,Finsupp.zero_apply,map_zero] at t
  rw [sum_eq_single_of_mem a ha] at t
  · simp [PowerSeries.coeff_X_pow,mem_support_iff.mp ha] at t
  intro b _ diff
  rw [coeff_monomial]
  split
  next e =>
    have v : a none ≠ b none := by
      intro z
      apply diff
      ext i
      cases i with
      | none => exact z.symm
      | some j => exact DFunLike.congr_fun e j
    simp [PowerSeries.coeff_X_pow,v]
  exact map_zero _

theorem germValue (y : I → Series) (P : Form I) :
    eval y (toGerm P) = aeval (assign PowerSeries.X y) P := by
  rw [testExpansion,toGerm,map_sum]
  apply sum_congr rfl
  intro a _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),smul_mul_assoc]
  rfl

theorem fixedTest (hp : p.Prime) {y : I → Series} (fix : ∀ i, y i ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) {P : Form I} (ne : P ≠ 0) :
    aeval (assign PowerSeries.X y) P ≠ 0 := by
  rw [← germValue]
  exact fun e => germNonzero ne (fixedFreedom hp fix li (germRegular P) e)
end ArticleI
