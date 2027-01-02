import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMarkedPoint
import ArticleOne.I4BaseFaceFunctional
import ArticleOne.I4BaseLink
import ArticleOne.I4DescensoPrintedRotClasses
import ArticleOne.I4DescensoLambertBase

noncomputable section
namespace I4Base.PrintedMark
open ArticleI I4Descenso

variable {I : Type} [Fintype I] {f : I → Series}

theorem varyingReciprocal [ExternalInput.Evertse] {b : ℕ} (hb : 2 ≤ b) (f : I → Series)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) : Conclusion f (1 / (b : K)) := by
  obtain ⟨S,hs,hsf⟩ := commonAlphabet f sol
  exact ⟨specializesReciprocal hb sol,PrintedFace.functionalDegree hs hsf⟩

theorem second [ExternalInput.Evertse] : A2 :=
  fun S hs _ hb _ _ _ sol =>
    ⟨specializesReciprocal hb (fun i => ⟨S,sol i⟩),PrintedFace.functionalDegree hs sol⟩

end I4Base.PrintedMark
