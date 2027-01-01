import RayActualMonomialEquation
import RayHilbertUpperBound

/-! Numerical block monomials are words of length exactly the total
of their prescribed block degrees. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem rayWordOfMonomial {S E : Type} [CommMonoid E] (s : Finset S) (y : S → E) (u : S → ℕ) :
    ∃ w : List S, w.length = ∑ j ∈ s, u j ∧ (w.map y).prod = ∏ j ∈ s, y j ^ u j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨w, length, prod⟩ := ih
    exact ⟨List.replicate (u j) j ++ w,
      by simp [Finset.sum_insert hj, length],
      by simp [Finset.prod_insert hj, prod]⟩

theorem rayBlockMonomials_inWords {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (x : ∀ i, J i → Series) (ξ : I → ℂ) (d : I → ℕ) :
    Set.range (rayAnalyticBlockMonomials x ξ d) ⊆
      {z : ℂ | ∃ w : List (Σ i, Option (J i)), w.length ≤ ∑ i, d i ∧
          (w.map (rayAnalyticBlockVector x ξ)).prod = z} := by
  classical
  rintro _ ⟨a, rfl⟩
  let y := rayAnalyticBlockVector x ξ
  obtain ⟨w, length, prod⟩ := rayWordOfMonomial Finset.univ y a.val
  refine ⟨w, ?_, ?_⟩
  · rw [length, Fintype.sum_sigma]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      (rayBlockWeight_eq_blockDegree a.val i).symm.trans (congrFun a.property i))
  · rw [prod, rayAnalyticBlockMonomials, aeval_def, eval₂_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun j => pow_zero (y j))]

end ArticleI.Manuscript
