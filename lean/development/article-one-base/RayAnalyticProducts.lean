import RayAnalytic
import Exact.Cyclotomic

/-! Multiplicative evaluation of convergent formal power series on the
open unit disc. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

private theorem rayHasSum_polynomial (P : Polynomial K) (z : ℂ) :
    HasSum (term (P : Series) z) (P.eval₂ embed z) := by
  have h : ∀ n ∉ P.support, term (P : Series) z n = 0 := by
    intro n hn
    simp [term, Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn]
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simpa only [term, Polynomial.coeff_coe] using hasSum_sum_of_ne_finset_zero h

theorem rayAnalyticSum_X (z : ℂ) : rayAnalyticSum PowerSeries.X z = z := by
  simpa only [rayAnalyticSum, Polynomial.coe_X, Polynomial.eval₂_X] using
    (rayHasSum_polynomial Polynomial.X z).tsum_eq

theorem rayAnalyticSum_one (z : ℂ) : rayAnalyticSum 1 z = 1 := by
  simpa only [rayAnalyticSum, Polynomial.coe_one, Polynomial.eval₂_one] using
    (rayHasSum_polynomial 1 z).tsum_eq

theorem rayAnalyticSum_mul {f g : Series} (hf : Converges f) (hg : Converges g) (z : ℂ)
    (inside : ‖z‖ < 1) : rayAnalyticSum (f*g) z = rayAnalyticSum f z * rayAnalyticSum g z :=
  (productSum (hf z inside).of_norm.hasSum (hg z inside).of_norm.hasSum).tsum_eq

theorem rayConverges_prod {S : Type} (s : Finset S) (f : S → Series)
    (conv : ∀ i, Converges (f i)) : Converges (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Polynomial.coe_one] using (convPoly 1)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact convMul (conv j) ih

theorem rayConverges_pow {f : Series} (conv : Converges f) (n : ℕ) : Converges (f^n) := by
  simpa using rayConverges_prod (Finset.univ : Finset (Fin n)) (fun _ => f) (fun _ => conv)

theorem rayAnalyticSum_prod {S : Type} (s : Finset S) (f : S → Series)
    (conv : ∀ i, Converges (f i)) (z : ℂ) (inside : ‖z‖ < 1) :
    rayAnalyticSum (∏ i ∈ s, f i) z = ∏ i ∈ s, rayAnalyticSum (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using rayAnalyticSum_one z
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      rayAnalyticSum_mul (conv j) (rayConverges_prod s f conv) z inside, ih]

theorem rayAnalyticSum_pow {f : Series} (conv : Converges f) (n : ℕ) (z : ℂ) (inside : ‖z‖ < 1) :
    rayAnalyticSum (f^n) z = rayAnalyticSum f z ^ n := by
  simpa using rayAnalyticSum_prod (Finset.univ : Finset (Fin n)) (fun _ => f) (fun _ => conv) z inside

end ArticleI.Manuscript
