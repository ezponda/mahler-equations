import RayConstantMatrix
import WindowExternalBase

namespace ArticleI.Manuscript.WindowRawArrays

/-- A.2 with the two specialized ray assumptions reduced to
the regular constant-matrix inputs of the manuscript's citations. -/
theorem reciprocalOfMinimalSumsAndRegularSystems
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, 3 ≤ n →
      PrimitiveBandFiniteness T (Fin n))
    (single : ConstantRaySpecialization) (pure : ConstantRayPurity) :
    Reciprocal :=
  reciprocalOfLongMinimalSumsAndRaySpecialization finite
    (singleOfConstantRaySpecialization single) (pureOfConstantRayPurity pure)

/-- Both original branches with exact arithmetic and regular-system
specialization premises exposed as arguments. -/
theorem theoremAOfMinimalSumsAndRegularSystems
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, 3 ≤ n →
      PrimitiveBandFiniteness T (Fin n))
    (single : ConstantRaySpecialization) (pure : ConstantRayPurity) :
    TheoremA :=
  ⟨MixedBaseMahler.twoPrimes, reciprocalOfMinimalSumsAndRegularSystems finite single pure⟩

end ArticleI.Manuscript.WindowRawArrays
