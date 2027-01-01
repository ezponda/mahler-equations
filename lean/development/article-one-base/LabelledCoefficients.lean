import Exact.SampleClearing

/-! The coefficients before fibre deletion in the signed window.
An occurrence is a variable together with its copy number. -/
noncomputable section
namespace ArticleI.LabelledCoefficients
open Finset MvPolynomial

-- Retain the argument order of the coefficient shorthand used by these proofs.
open scoped Classical
variable {J : Type}

def copies (m : J →₀ ℕ) : Finset (Σ i : J, Fin (m i)) :=
  m.support.sigma (fun i => (Finset.univ : Finset (Fin (m i))))

theorem copyProduct (g : J → Series) (m : J →₀ ℕ) :
    (∏ i ∈ copies m, g i.1) = m.prod (fun j e => g j ^ e) := by
  rw [copies,Finset.prod_sigma,Finsupp.prod]
  apply Finset.prod_congr rfl
  intro i _
  simp

def filterCopies (m : J →₀ ℕ) : Finset (Option (Σ i : J, Fin (m i))) :=
  insert none ((copies m).map ⟨some,Option.some_injective _⟩)

def factors (g : J → Series) (W : Polynomial K) (m : J →₀ ℕ) :
    Option (Σ i : J, Fin (m i)) → Series
  | none => (W : Series)
  | some i => g i.1

theorem productFilter (g : J → Series) (W : Polynomial K) (m : J →₀ ℕ) :
    (∏ i ∈ filterCopies m, factors g W m i) =
      (W : Series) * m.prod (fun j e => g j ^ e) := by
  rw [filterCopies,prod_insert (by simp),prod_map]
  exact congrArg ((W : Series) * ·) (copyProduct g m)

theorem filteredCoefficient (g : J → Series) (P : MvPolynomial J ℚ) (W : Polynomial K)
    (n : ℕ) :
    PowerSeries.coeff n (filtered g P W) =
      ∑ m ∈ P.support,
        algebraMap ℚ K (AddMonoidAlgebra.coeff P m) *
          ∑ l ∈ (filterCopies m).finsuppAntidiag n,
              ∏ i ∈ filterCopies m, PowerSeries.coeff (l i) (factors g W m i) := by
  have eq : filtered g P W =
      ∑ m ∈ P.support, algebraMap ℚ K (AddMonoidAlgebra.coeff P m) • ∏ i ∈ filterCopies m, factors g W m i := by
    conv_lhs => unfold filtered; rw [P.as_sum]
    rw [map_sum,map_sum,mul_sum]
    apply sum_congr rfl
    intro m _
    rw [map_monomial,aeval_monomial,productFilter,PowerSeries.smul_eq_C_mul,PowerSeries.algebraMap_apply]
    change (↑W : Series) * (PowerSeries.C (algebraMap ℚ K (AddMonoidAlgebra.coeff P m)) * _) =
      PowerSeries.C (algebraMap ℚ K (AddMonoidAlgebra.coeff P m)) * ((↑W : Series) * _)
    ring
  rw [eq,map_sum]
  apply sum_congr rfl
  intro m _
  rw [PowerSeries.coeff_smul,smul_eq_mul,PowerSeries.coeff_prod]

end ArticleI.LabelledCoefficients

namespace ArticleI.LabelledCoefficients
open Finset
open scoped Classical
variable {ι π : Type}

/-- Grouping actual series factors by a fixed assignment to filter positions.
All over-cap fibre contributions vanish after this regrouping. -/
theorem removeHighFibres (f : ι → Series) (s : Finset ι) (cover : ι → π)
    (positions : Finset π) (into : ∀ i ∈ s, cover i ∈ positions)
    (cap : π → ℕ) (Q : π → Polynomial K)
    (grouped : ∀ j ∈ positions, (∏ i ∈ s with cover i = j, f i) = (Q j : Series))
    (bounds : ∀ j ∈ positions, (Q j).natDegree ≤ cap j) (n : ℕ) :
    PowerSeries.coeff n (∏ i ∈ s, f i) =
      ∑ l ∈ positions.finsuppAntidiag n with (∀ j ∈ positions, l j ≤ cap j),
        ∏ j ∈ positions, (Q j).coeff (l j) := by
  rw [← prod_fiberwise_of_maps_to into f]
  have eg : (∏ j ∈ positions, ∏ i ∈ s with cover i = j, f i) =
      (∏ j ∈ positions, (Q j : Series)) := prod_congr rfl grouped
  rw [eg,PowerSeries.coeff_prod]
  simp only [Polynomial.coeff_coe]
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx outside
  have fail : ∃ j ∈ positions, cap j < x j := by
    simpa [mem_filter,hx,not_forall,not_le] using outside
  obtain ⟨j,hj,hlt⟩ := fail
  exact prod_eq_zero hj (Polynomial.coeff_eq_zero_of_natDegree_lt ((bounds j hj).trans_lt hlt))

end ArticleI.LabelledCoefficients

namespace ArticleI.LabelledCoefficients
open Finset
open scoped Classical
variable {ι : Type}

/-- If every seed at one filter position has a denominator power
of the same polynomial, cancellation preserves the degree budget. -/
theorem clearPosition (I : Finset ι) (D W : Polynomial K) (budget H : ℕ)
    (f : ι → Series) (N : ι → Polynomial K) (k : ι → ℕ)
    (dD : D.natDegree ≤ H) (sumBound : ∑ i ∈ I, k i ≤ budget)
    (rep : ∀ i ∈ I, (D : Series)^k i * f i = (N i : Series))
    (num : ∀ i ∈ I, (N i).natDegree ≤ k i * H) :
    ∃ Q : Polynomial K,
      ((D : Series)^budget * (W : Series)) * ∏ i ∈ I, f i = (Q : Series) ∧
      Q.natDegree ≤ budget*H + W.natDegree := by
  let t := ∑ i ∈ I, k i
  let Q := D^(budget-t) * W * ∏ i ∈ I, N i
  refine ⟨Q,?_,?_⟩
  · have eq : (D : Series)^t * ∏ i ∈ I, f i = ∏ i ∈ I, (N i : Series) := by
      rw [show (D : Series)^t = ∏ i ∈ I, (D : Series)^k i by rw [← prod_pow_eq_pow_sum]]
      rw [← prod_mul_distrib]
      exact prod_congr rfl rep
    rw [show budget = (budget-t)+t by exact (Nat.sub_add_cancel sumBound).symm,pow_add]
    change (_ * _) * _ = (Q : Series)
    rw [show (Q : Series) = (D : Series)^(budget-t) * (W : Series) * ∏ i ∈ I, (N i : Series) by
      simp only [Q,Polynomial.coe_mul,Polynomial.coe_pow]; congr 1; exact map_prod Polynomial.coeToPowerSeries.ringHom _ _]
    rw [← eq]
    ring
  · have b1 := Polynomial.natDegree_pow_le_of_le (budget-t) dD
    have b2 := (Polynomial.natDegree_prod_le I N).trans (sum_le_sum num)
    rw [← sum_mul] at b2
    change (∏ i ∈ I, N i).natDegree ≤ t*H at b2
    have bound : Q.natDegree ≤ (D^(budget-t)*W).natDegree + (∏ i ∈ I, N i).natDegree := Polynomial.natDegree_mul_le
    have bound' := (Polynomial.natDegree_mul_le :
      (D^(budget-t)*W).natDegree ≤ (D^(budget-t)).natDegree + W.natDegree)
    change Q.natDegree ≤ _
    have eq : (budget-t)*H + t*H = budget*H := by rw [← add_mul,Nat.sub_add_cancel sumBound]
    omega

end ArticleI.LabelledCoefficients

namespace ArticleI.LabelledCoefficients
open Finset
open scoped Classical

/-- A periodic coefficient sequence, started at index one, has numerator
degree at most its period after clearing by one binomial. -/
theorem periodicDegreeZero (period : ℕ) (hp : 0 < period) (u : ℕ → K)
    (periodic : ∀ n : ℕ, 0 < n → u (n+period) = u n) :
    ∃ Q : Polynomial K, Q.natDegree ≤ period ∧
      (1 - PowerSeries.X^period) *
        PowerSeries.mk (fun n => if n = 0 then 0 else u n) = (Q : Series) := by
  let f : Series := PowerSeries.mk (fun n => if n = 0 then 0 else u n)
  let N := ∑ i ∈ range (period+1), Polynomial.monomial i (PowerSeries.coeff i f)
  have nc (n : ℕ) : N.coeff n = if n ≤ period then PowerSeries.coeff n f else 0 := by
    rw [show N = _ from rfl,Polynomial.finsetSum_coeff]
    by_cases h : n ≤ period
    · rw [if_pos h,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
      · simp
      · intro b _ ne
        simp [Polynomial.coeff_monomial,ne]
    · rw [if_neg h]
      apply sum_eq_zero
      intro b hb
      simp [Polynomial.coeff_monomial,show b ≠ n by have := mem_range.mp hb; omega]
  refine ⟨N,?_,?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [nc,if_neg (not_le_of_gt hn)]
  · apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n ((1 - PowerSeries.X^period) * f) = _
    rw [sub_mul,one_mul,map_sub,mul_comm (PowerSeries.X^period),PowerSeries.coeff_mul_X_pow',
      Polynomial.coeff_coe,nc]
    by_cases h : n ≤ period
    · rw [if_pos h]
      have z : (if period ≤ n then PowerSeries.coeff (n-period) f else 0) = 0 := by
        split
        · rw [show n-period = 0 by omega]
          simp [f]
        · rfl
      rw [z,sub_zero]
    · have ple : period ≤ n := by omega
      rw [if_neg h,if_pos ple]
      simp only [f,PowerSeries.coeff_mk,if_neg (show n ≠ 0 by omega),
        if_neg (show n-period ≠ 0 by omega),sub_eq_zero]
      have eq := periodic (n-period) (by omega)
      rwa [Nat.sub_add_cancel ple] at eq
end ArticleI.LabelledCoefficients

namespace ArticleI.LabelledCoefficients
open Finset MvPolynomial
open scoped Classical
variable {J : Type}

/-- Expanding any occurrence into finitely many contributions keeps its copy
label. The filter can also be expanded by using the factor indexed by none. -/
theorem expandEachOccurrence (g : J → Series) (P : MvPolynomial J ℚ) (W : Polynomial K)
    (n : ℕ) (T : ∀ (m : J →₀ ℕ), Option (Σ i : J, Fin (m i)) → Type)
    (terms : ∀ m i, ℕ → Finset (T m i))
    (weight : ∀ m i, ℕ → T m i → K)
    (read : ∀ m i d, PowerSeries.coeff d (factors g W m i) =
      ∑ a ∈ terms m i d, weight m i d a) :
    PowerSeries.coeff n (filtered g P W) =
      ∑ m ∈ P.support,
        algebraMap ℚ K (AddMonoidAlgebra.coeff P m) *
          ∑ l ∈ (filterCopies m).finsuppAntidiag n,
            ∑ p ∈ (filterCopies m).pi (fun i => terms m i (l i)),
              ∏ i ∈ (filterCopies m).attach, weight m i.val (l i.val) (p i.val i.property) := by
  rw [filteredCoefficient]
  simp_rw [read,Finset.prod_sum]

end ArticleI.LabelledCoefficients

namespace ArticleI.LabelledCoefficients
open Finset MvPolynomial
open scoped Classical
variable {J : Type}

def coefficientSum (P : MvPolynomial J ℚ) (n : ℕ)
    (weights : ∀ (m : J →₀ ℕ), Option (Σ i : J, Fin (m i)) → ℕ → K) : K :=
  ∑ m ∈ P.support,
    algebraMap ℚ K (AddMonoidAlgebra.coeff P m) *
      ∑ l ∈ (filterCopies m).finsuppAntidiag n,
        ∏ i ∈ filterCopies m, weights m i (l i)

theorem filteredCoefficientSum (g : J → Series) (P : MvPolynomial J ℚ)
    (W : Polynomial K) (n : ℕ) :
    PowerSeries.coeff n (filtered g P W) =
      coefficientSum P n (fun m i d => PowerSeries.coeff d (factors g W m i)) :=
  filteredCoefficient g P W n

end ArticleI.LabelledCoefficients
