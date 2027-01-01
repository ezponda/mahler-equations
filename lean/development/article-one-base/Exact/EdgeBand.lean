import Exact.PeriodReduction

/-! Uniform occupied blocks of the inverse edge polynomial. Extraction
uses the coefficient in the cofactor product after truncation, so that
cancellation of the original numerator face is allowed. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
open scoped Classical
variable {S : Alphabet} {L : Labels} {d h n : ℕ}

theorem inverseBlock {D : Polynomial K} {U : Series} {r : K} (nr : r ≠ 0)
    (deg : 0 < D.natDegree) (eq : (D : Series) * U = C r) (start : 0 < n) :
    ∃ j, n ≤ j ∧ j < n+D.natDegree ∧ coeff j U ≠ 0 := by
  by_contra! silent
  let b := n+D.natDegree
  have t : trunc b U = trunc n U := by
    apply Polynomial.ext
    intro j
    rw [coeff_trunc,coeff_trunc]
    by_cases v : j < n
    · rw [if_pos v,if_pos (show j < b by unfold b;omega)]
    rw [if_neg v]
    split
    next hi => exact silent j (by omega) hi
    rfl
  have tn : (trunc n U).natDegree < n := by
    cases n with
    | zero => omega
    | succ i => exact natDegree_trunc_lt U i
  have lt : (D * trunc n U).natDegree < b :=
    Polynomial.natDegree_mul_le.trans_lt (by unfold b;omega)
  have e := congrArg (trunc b) eq
  rw [← trunc_mul_trunc (D:Series) U,t,← Polynomial.coe_mul,trunc_coe_eq_self lt,
    ← Polynomial.coe_C,trunc_coe_eq_self (by simp [b];omega)] at e
  have z : D * trunc n U ≠ 0 := by rw [e];exact Polynomial.C_ne_zero.mpr nr
  have w := congrArg Polynomial.natDegree e
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z),
    Polynomial.natDegree_C] at w
  omega

theorem labelOfExpression (hs : PrimeSet S) (A : L → MvPolynomial S K)
    (i : L) (a : S →₀ ℕ) (nz : (A i).coeff a ≠ 0)
    (big : h < index S a) (nd : ¬d ∣ index S a) : largeLabel d h (expression S L A) := by
  refine ⟨index S a,i.val,(A i).coeff a,big,nd,nz,?_⟩
  let W := avoids (index S a) i.val
  rw [expression,← add_sum_erase _ _ (mem_univ i),add_sub_right_comm]
  apply W.add_mem
  · rw [applyOp,← add_sum_erase _ _ (MvPolynomial.mem_support_iff.mpr nz),
      add_sub_cancel_left]
    apply W.sum_mem
    intro b hb
    apply W.smul_mem
    exact Submodule.subset_span ⟨_,indexPos hs b,i.val,
      Or.inl (fun z => (mem_erase.mp hb).1 (indexInj hs z)),rfl⟩
  apply W.sum_mem
  intro j hj
  rw [applyOp]
  apply W.sum_mem
  intro b _
  apply W.smul_mem
  exact Submodule.subset_span ⟨_,indexPos hs b,j.val,
    Or.inr (fun z => (mem_erase.mp hj).1 (Subtype.ext z)),rfl⟩

theorem edgeBand (hs : PrimeSet S) {D : Polynomial K} {U : Series} {r : K} (nr : r ≠ 0)
    (deg : 0 < D.natDegree) (eq : (D : Series) * U = C r) (start : 0 < n)
    (P : L → MvPolynomial S K) (i : L) (A B : MvPolynomial S K) (e : ℕ → S →₀ ℕ)
    {M : ℕ} (size : ∀ a ∈ A.support, index S a ≤ M)
    (band : ∀ j, n ≤ j → j < n+D.natDegree →
      coeff j U = (A * P i + B).coeff (e j) ∧ B.coeff (e j) = 0 ∧
      M*h < index S (e j) ∧ ¬ d ∣ index S (e j)) :
    largeLabel d h (expression S L P) := by
  obtain ⟨j,lo,hi,nz⟩ := inverseBlock nr deg eq start
  obtain ⟨face,zero,lt,nd⟩ := band j lo hi
  rw [face,MvPolynomial.coeff_add,zero,add_zero,MvPolynomial.coeff_mul] at nz
  obtain ⟨⟨a,b⟩,mem,t⟩ := exists_ne_zero_of_sum_ne_zero nz
  have w : a+b = e j := mem_antidiagonal.mp mem
  rw [← w,indexAdd] at lt nd
  have v := size a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul t))
  exact labelOfExpression hs P i b (right_ne_zero_of_mul t)
    (lt_of_not_ge (fun z => lt.not_ge (Nat.mul_le_mul v z)))
    (fun z => nd (dvd_mul_of_dvd_right z _))
end ArticleI
