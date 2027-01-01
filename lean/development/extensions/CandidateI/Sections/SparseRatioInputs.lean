import CandidateI.Sections.SparseRatio
import CandidateI.Sections.ContactPrintedInputs

/-!
# Article I, Section 14: the concentration bound (sp:ratio), from input (b)

* `ratio_of_logarithmBound`: with the public statement of input (b) as its only hypothesis.
* `ratio_bound`: with input (b) supplied by the Matveev development.
The `run_meta` block fails unless the closures of `ratio_of_gap` and `ratio_of_logarithmBound` avoid the Matveev
development and the subspace provider, and the closure of `ratio_bound` avoids the subspace provider.
-/

set_option autoImplicit false
open ArticleI I4Dispersa

namespace CandidateI.Sections

variable {S : Alphabet}

/-- **Proof of Lemma 14.3, the concentration bound (sp:ratio)**, for every `0 < δ < 1/(5(C+1))`, with the constant `C ≥ 1`
of (sp:gap), which depends only on `S`. Uses: input (b), as the hypothesis `b`. Difference: see `RatioStatement` and
`ratio_of_gap`. -/
theorem ratio_of_logarithmBound (b : MahlerEquations.ArticleI.LogarithmBound) (hs : PrimeSet S) :
    ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ RatioStatement S C :=
  ratio_of_logs hs (CandidateTrust.LogLink.logInput_of_baker (MahlerEquations.ArticleI.logarithmBound_iff.mp b) hs)

/-- **Proof of Lemma 14.3, the concentration bound (sp:ratio)**, for every `0 < δ < 1/(5(C+1))`, with the constant `C ≥ 1`
of (sp:gap), which depends only on `S`. Uses: input (b), through the Matveev development. -/
theorem ratio_bound (hs : PrimeSet S) : ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ RatioStatement S C :=
  ratio_of_logs hs (logInput_fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs)

end CandidateI.Sections

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let provider : List Name := [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic]
  let mods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let size ← checkUnion #[``CandidateI.Sections.ratio_of_logarithmBound, ``CandidateI.Sections.ratio_of_gap]
    (provider ++ [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]) (mods ++ [`Matveev])
  let size' ← checkUnion #[``CandidateI.Sections.ratio_bound] provider mods
  logInfo m!"(sp:ratio): closures as stated (unions {size}, {size'})"
