import ArticleOne.BLogMean
import Mathlib.Analysis.Complex.JensenFormula
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D k : ℕ} {z : ℂ}

def value (f : Series) (z : ℂ) := ∑' n, term f z n

theorem series_mul {f g : Series} {x y : ℂ} (p : HasSum (term f z) x)
    (q : HasSum (term g z) y) : HasSum (term (f*g) z) (x*y) := by
  have E : term (f*g) z = fun n => ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n,
      term f z i.1 * term g z i.2 := by
    funext n
    rw [term,PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [term,term,map_mul,← Finset.HasAntidiagonal.mem_antidiagonal.mp hi,pow_add]
    ring
  rw [E,← p.tsum_eq,← q.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    p.summable.norm q.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    p.summable.norm q.summable.norm).of_norm.hasSum

theorem test_sum (v : Fin k → Weight S M b D) (Q : ZPoly (Fin k)) (hz : ‖z‖ < 1) :
    HasSum (term (testSeries v Q) z) (atPoint Q z (fun i => value (series v i) z)) := by
  unfold testSeries atPoint
  induction Q using MvPolynomial.induction_on with
  | C P =>
    rw [MvPolynomial.map_C,MvPolynomial.eval_C,MvPolynomial.eval₂_C]
    change HasSum (term (P : Series) z) (P.eval₂ embed z)
    rw [Polynomial.eval₂_eq_sum_range]
    simpa [term] using hasSum_sum_of_ne_finset_zero
      (f := term (P : Series) z) (s := Finset.range (P.natDegree+1))
      (fun i hi => by simp [term,Polynomial.coeff_eq_zero_of_natDegree_lt
        (show P.natDegree < i by simp at hi;omega)])
  | add P Q hp hq =>
    rw [map_add,map_add,MvPolynomial.eval₂_add]
    exact (hp.add hq).congr fun n => by simp [term,add_mul]
  | mul_X P i hp =>
    rw [map_mul,MvPolynomial.map_X,map_mul,MvPolynomial.eval_X,MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]
    exact series_mul hp ((v i).converges z hz).of_norm.hasSum
end I6B
