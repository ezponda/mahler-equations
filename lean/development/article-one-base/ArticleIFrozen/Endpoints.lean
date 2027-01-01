import FurtherStatements
import ArticleIReciprocalWithReleasedProvider
import FunctionalRankR1

/-! Release endpoints linked to the published arithmetic proof in Lean 4.34.1. -/

namespace ArticleI.R2D1

/-- The reciprocal branch of the printed rank theorem, including functional rank. -/
theorem reciprocalRankAndIdeal {I : Type} [Fintype I] {S : Alphabet}
    (primes : PrimeSet S) {b : ℕ} (hb : 2 ≤ b) (f : I → Series)
    (sol : ∀ i, SolutionOn S (f i)) :
    Specializes f (1 / (b : K)) ∧ R1.functionalDegree f = (classRank f : Cardinal) :=
  R1.reciprocalRankAndIdeal
    (show Manuscript.PublishedEffectiveSubspaceTheorem from w546447.w765667)
    primes hb f sol

end ArticleI.R2D1
