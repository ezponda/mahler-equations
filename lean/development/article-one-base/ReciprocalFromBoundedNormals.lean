import SubspaceBoundedNormals
import ReciprocalFromSubspace

namespace ArticleI.Manuscript.WindowRawArrays

/-- The original A.2 with the large primitive hyperplane bound as its
arithmetic input. The system specialization inputs are unchanged. -/
theorem reciprocalOfBoundedPrimitiveNormals
    (arithmetic : LargePrimitiveHyperplaneBound)
    (single : ConstantRaySpecialization) (pure : ConstantRayPurity) :
    Reciprocal :=
  reciprocalOfRationalSubspace (rationalPadicSubspaceOfBoundedPrimitiveNormals arithmetic) single pure

end ArticleI.Manuscript.WindowRawArrays
