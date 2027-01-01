import ReciprocalPurityEndpoint
import ReciprocalSingleFromFunctional

/-! The numerical specialization inputs of A.2 from the reciprocal
lifting theorem and the one-base formal functional criterion. -/
namespace ArticleI.Manuscript

set_option autoImplicit false

theorem reciprocalOfSubspaceAndFunctional (arithmetic : RationalPadicSubspaceTheorem)
    (functional : RayFunctionalConstantSystem) : ArticleI.Reciprocal :=
  reciprocalOfSubspaceAndSingle arithmetic (reciprocalSingleFromFunctional arithmetic functional)

theorem reciprocalOfPublishedSubspaceAndFunctional (arithmetic : PublishedEffectiveSubspaceTheorem)
    (functional : RayFunctionalConstantSystem) : ArticleI.Reciprocal :=
  reciprocalOfSubspaceAndFunctional (rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace arithmetic)))) functional

end ArticleI.Manuscript
