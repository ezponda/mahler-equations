import WindowSupply
import WindowShortSums

namespace ArticleI.Manuscript.WindowRawArrays

/-- In a minimal nonzero cancellation with at most two labels, primitivity
already gives finiteness. Only lengths at least three use the external
integer minimal-sum theorem. -/
theorem separatedSamplesOfLongMinimalSums
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, 3 ≤ n →
      PrimitiveBandFiniteness T (Fin n)) :
    separatedSamples :=
  separatedSamplesOfMinimalSums fun T hs n => by
    by_cases small : n ≤ 2
    · exact primitiveBandFiniteness_short T n small
    · exact finite T hs n (by omega)

/-- The reciprocal branch with just the nontrivial minimal-sum lengths
and the two external ray specialization inputs. -/
theorem reciprocalOfLongMinimalSumsAndRaySpecialization
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, 3 ≤ n →
      PrimitiveBandFiniteness T (Fin n))
    (single : Roots.Single) (pure : Roots.Pure) :
    Reciprocal :=
  MixedBaseMahler.reciprocalConditional
    (Roots.rays MixedBaseMahler.twoPrimes single pure) (separatedSamplesOfLongMinimalSums finite)

/-- The two original branches of Theorem A with the remaining external
input types exposed in the declaration. -/
theorem theoremAOfLongMinimalSumsAndRaySpecialization
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, 3 ≤ n →
      PrimitiveBandFiniteness T (Fin n))
    (single : Roots.Single) (pure : Roots.Pure) :
    TheoremA :=
  ⟨MixedBaseMahler.twoPrimes, reciprocalOfLongMinimalSumsAndRaySpecialization finite single pure⟩

end ArticleI.Manuscript.WindowRawArrays
