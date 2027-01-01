import ArticleOne.I4DescensoIndependentRoutes
import ArticleOne.I4DescensoMarkedEndpoint

/- Check the R6b marked conclusion directly against the pre-existing R4
   declarations. No claim is made here about named classes of real numbers. -/
namespace R6bMarkedCheck
open ArticleI I4Descenso

theorem marked {a : ArticleI.K} {e : ℕ} (h : MarkedPoint a e)
    {I : Type} [Fintype I] (f : I → Series)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) : I4Base.Conclusion f a :=
  ⟨I4Base.PrintedMark.specializes (pointInclusion a) (pointGenerator a) e h sol,
    I4Descenso.IndependentRoutes.functionalDegree f sol⟩

end R6bMarkedCheck
