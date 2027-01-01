import ArticleIFrozen.Endpoints
import ArticleIFrozen.RotationSubspace
import ArticleIFrozen.PolarFiber
import ArticleIFrozen.ActiveRow
import ArticleIFrozen.DegreeIteration

/-! This audit root checks the release endpoints and the exact new proof modules. -/

open ArticleI

example : TheoremA := ⟨MixedBaseMahler.twoPrimes, Manuscript.reciprocalWithReleasedProvider⟩
