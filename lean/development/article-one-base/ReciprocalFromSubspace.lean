import EvertseRationalDescent
import RaySpecializationEndpoint

namespace ArticleI.Manuscript.WindowRawArrays

/-- The arithmetic input to the signed samples follows from the
rational p-adic subspace theorem by Evertse's descent. -/
theorem separatedSamplesOfRationalSubspace (arithmetic : RationalPadicSubspaceTheorem) :
    separatedSamples :=
  separatedSamplesOfMinimalSums (primitiveBandFinitenessOfSubspace arithmetic)

/-- A.2 with the entire primitive-tuple descent supplied and the
external arithmetic and regular-system theorems explicit. -/
theorem reciprocalOfRationalSubspace
    (arithmetic : RationalPadicSubspaceTheorem)
    (single : ConstantRaySpecialization) (pure : ConstantRayPurity) :
    Reciprocal :=
  reciprocalOfMinimalSumsAndRegularSystems
    (fun S hs n _ => primitiveBandFinitenessOfSubspace arithmetic S hs n) single pure

end ArticleI.Manuscript.WindowRawArrays
