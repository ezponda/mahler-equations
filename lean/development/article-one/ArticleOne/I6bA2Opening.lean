import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I6bA2Marked
import ArticleOne.I4R4Final

namespace I6bA2
open ArticleI I4Base I4ExternalInputs
open scoped Classical
noncomputable section

def SmallCase {I : Type} (f : I → Series) : Prop :=
  ∃ S, PrimeSet S ∧ S.card ≤ 2 ∧ ∀ i, SolutionOn S (f i)

def MarkedCase (a : K) : Prop := ∃ e : ℕ, PowerCondition a e

def PolynomialCase {I : Type} (f : I → Series) : Prop :=
  ∀ i, ∃ S, PolynomialSolution S (f i)

/-- The three alternatives in R6b, opening.tex. -/
def OpeningTheorem : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → Series) (a : K), InDisc a →
    (∀ i, ∃ S, SolutionOn S (f i)) →
    (SmallCase f ∨ MarkedCase a ∨ PolynomialCase f) → Conclusion f a

/-- The external premise is used only with polynomial right-hand sides. -/
theorem openingBranchwise [ExternalInput.Evertse] {I : Type} [Fintype I] (f : I → Series) (a : K)
    (ha : InDisc a) (sol : ∀ i, ∃ S, SolutionOn S (f i))
    (casesA : SmallCase f ∨ MarkedCase a ∨ (PolynomialCase f ∧ I4Base.AllPrimeLogs)) :
    Conclusion f a := by
  rcases casesA with ⟨S,hs,hsize,hf⟩ | he | ⟨hf,mat⟩
  · exact I4R4Final.first S hs hsize a ha I f hf
  · exact second I f a ha he sol
  · exact varyingPolynomial (I4R4Final.third mat) ha f hf

theorem opening [ExternalInput.Evertse] (mat : I4Base.AllPrimeLogs) : OpeningTheorem := by
  intro I _ f a ha sol casesA
  exact openingBranchwise f a ha sol (casesA.imp id (Or.imp id (fun hf => ⟨hf,mat⟩)))

end
end I6bA2
