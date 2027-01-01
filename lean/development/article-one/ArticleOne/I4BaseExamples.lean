import ArticleOne.I4BaseRank
namespace I4Base
open ArticleI

theorem pairIndependent (x : K) (hx : InDisc x) : IndependentAt pair x :=
  (atPointIff hx).mp (MixedBaseMahler.twoPrimes 2 3 (by decide) (by decide) (by decide) x hx)

theorem pascalBoxes : PascalRectangles := pascalRectanglesOf pairIndependent
theorem pascalAtTwoThirds : PascalPair := pascalPairOf (pairIndependent _ twoThirds)

end I4Base
