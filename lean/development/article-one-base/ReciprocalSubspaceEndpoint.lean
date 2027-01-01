import ReciprocalFunctionalEndpoint
import RayFunctionalConstantSystemProof

/-! Article I, A.2, from its sole arithmetic input. -/
namespace ArticleI.Manuscript

set_option autoImplicit false

theorem reciprocalOfSubspace (arithmetic : RationalPadicSubspaceTheorem) : ArticleI.Reciprocal :=
  reciprocalOfSubspaceAndFunctional arithmetic rayFunctionalConstantSystem

theorem reciprocalOfPublishedSubspace (arithmetic : PublishedEffectiveSubspaceTheorem) : ArticleI.Reciprocal :=
  reciprocalOfPublishedSubspaceAndFunctional arithmetic rayFunctionalConstantSystem

end ArticleI.Manuscript
