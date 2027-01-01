import trust.CutMatveev
import CandidateI.PowersCases

/-!
# The candidate premise `ThirdAtEmbeddingHypothesis` from Baker's bound

`CandidateI.PowersCases.ThirdAtEmbeddingHypothesis` (Theorem A(3) at a complex embedding) is
discharged in the candidate file by the stable `Transport104.thirdAtEmbedding`, whose proof uses
the Matveev library. Here it is derived from the conditional theorem
`CandidateTrust.Baker.Transport104.thirdAtEmbedding` of `trust.CutMatveev`, so the candidate
theorems `spec_iota` and `firstpowers_iota` hold under `CandidateTrust.BakerInterface` alone.

CONDITIONAL on `BakerInterface`. The `run_meta` block checks that the closures of
`thirdAtEmbedding_of_baker`, `spec_iota` and `firstpowers_iota` contain no constant of the Matveev
library and none of its entry names.
-/

namespace CandidateTrust.PowersLink

/-- Theorem A(3) at a complex embedding, CONDITIONAL on `BakerInterface`. -/
theorem thirdAtEmbedding_of_baker (baker : CandidateTrust.BakerInterface) :
    CandidateI.PowersCases.ThirdAtEmbeddingHypothesis := by
  intro T hT σ α hα lt J _ f sol
  exact (CandidateTrust.Baker.Transport104.thirdAtEmbedding baker hT σ hα lt f sol).2.1

end CandidateTrust.PowersLink

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateTrust.PowersLink.thirdAtEmbedding_of_baker,
      ``CandidateI.PowersCases.spec_iota, ``CandidateI.PowersCases.firstpowers_iota]
    [``Matveev.matveev_real, ``Matveev.matveev, ``Port103.provider, ``Port103.realQ] [`Matveev]
  logInfo m!"CUTRESULT CandidateI.PowersCases.ThirdAtEmbeddingHypothesis level=baker theorem=CandidateTrust.PowersLink.thirdAtEmbedding_of_baker closure={size}"
