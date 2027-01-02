import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.Run102Lift
import ArticleOne.I4ExternalInputs

/-! Corollaries 2.5 and 2.6 with Theorem A supplied by the inherited proof,
whose only premise beyond the standard axioms is input (b)
(used for A(3)). -/

open ArticleI MvPolynomial
open scoped Classical Polynomial
noncomputable section
namespace I4Base.Run102

/-- Corollary 2.5 (lifting without an increase in degree). -/
theorem liftdegreeOfRealQ [ExternalInput.Evertse] (m : I4Base.AllPrimeLogs) {I : Type} [Fintype I]
    (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), (OpeningCases f a ∨ ∃ e, printedMark a e) → B.LiftsAt a ha :=
  uniformLiftingAtOpeningOrMark (I4ExternalInputs.openingOfRealQ m).1 f hf

/-- Corollary 2.6 (homogeneous lifting). -/
theorem homliftOfRealQ [ExternalInput.Evertse] (m : I4Base.AllPrimeLogs) {I : Type} [Fintype I]
    (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a) (allowed : OpeningCases f a ∨ ∃ e, printedMark a e)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 :=
  homogeneousLifting (I4ExternalInputs.openingOfRealQ m).1 f hf a ha allowed P d hom rel

end I4Base.Run102
