import Candidate
import Lattices.Replay
import Lattices.Lambert
import Lattices.Clearing

/-! Integrated theorem statements for the two-prime, reciprocal and infinite cases. -/

namespace MixedBaseMahler

theorem twoPrimes : ArticleI.TwoPrimes := ArticleI.prescribed

theorem pascal : ArticleI.PascalPair ∧ ArticleI.PascalRectangles :=
  ArticleI.pascalValues

theorem infiniteSelection : Lattice.Article Cert.reserve := Cert.article

/-- The two formal inputs for the unrestricted reciprocal assertion remain explicit. -/
theorem reciprocalConditional
    (rays : ArticleI.rayInput) (samples : ArticleI.separatedSamples) :
    ArticleI.Reciprocal := ArticleI.reciprocalOfSeparation rays samples

end MixedBaseMahler
