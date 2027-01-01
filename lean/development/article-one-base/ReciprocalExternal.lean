import PublishedSubspaceInterface
import RayPurityRank

namespace ArticleI.Manuscript

/-- The unreduced conclusion of A.2 with the three external results
visible at their mathematical use sites. -/
theorem reciprocalOfPublishedSubspaceAndRayRank
    (arithmetic : PublishedEffectiveSubspaceTheorem)
    (specialize : ConstantRaySpecialization)
    (rank : ConstantRayRankAdditivity) :
    ArticleI.Reciprocal :=
  reciprocalOfPublishedEffectiveSubspace arithmetic specialize (pureOfConstantRayRankAdditivity rank)

end ArticleI.Manuscript
