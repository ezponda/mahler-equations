import CandidateI.Sections.ContactPrinted
import MahlerEquations.ArticleI.PublishedInputs
import trust.LogLink
import trust.CutLib
import ArticleOne.I4DispersaLogInput
import ArticleOne.Endpoints

/-!
# Article I, Lemma 14.3 (`sp:contact`), from input (b)

* `lemma_14_3_of_logarithmBound`: the lemma with the public statement of input (b), `LogarithmBound` of
  `MahlerEquations/ArticleI/PublishedInputs.lean`, as its only hypothesis.
* `lemma_14_3`: the lemma with input (b) supplied by the Matveev development.
The `run_meta` block fails unless the closures of `lemma_14_3_of_logarithmBound` and of `lemma_14_3_of_gap` avoid the
Matveev development and the subspace provider, and the closure of `lemma_14_3` avoids the subspace provider.
-/

set_option autoImplicit false
open ArticleI I4Dispersa

namespace CandidateI.Sections

variable {S : Alphabet}

/-- **Lemma 14.3** (Contact for sections of a sparse series; label `sp:contact`), with the constant `C ≥ 1` of (sp:gap),
which depends only on `S`.
Uses: input (b), as the hypothesis `b`. `LogarithmBound` is input (b) as printed in Section 3: for distinct primes
`p_1, …, p_k` there is `C` with `|∑ b_i log p_i| ≥ B^{-C}` whenever `B ≥ 2`, `b_i ∈ ℤ`, `|b_i| ≤ B` and the sum is not
zero; the constant `C` is any real number, with no claim that it is effective. -/
theorem lemma_14_3_of_logarithmBound (b : MahlerEquations.ArticleI.LogarithmBound) (hs : PrimeSet S) :
    ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ ContactStatement hs C :=
  lemma_14_3_of_logs hs (CandidateTrust.LogLink.logInput_of_baker
    (MahlerEquations.ArticleI.logarithmBound_iff.mp b) hs)

/-- **Lemma 14.3** (Contact for sections of a sparse series; label `sp:contact`), with the constant `C ≥ 1` of (sp:gap),
which depends only on `S`. Uses: input (b), through the Matveev development. -/
theorem lemma_14_3 (hs : PrimeSet S) :
    ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ ContactStatement hs C :=
  lemma_14_3_of_logs hs (logInput_fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs)

end CandidateI.Sections

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let provider : List Name := [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic]
  let mods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let size ← checkUnion #[``CandidateI.Sections.lemma_14_3_of_logarithmBound, ``CandidateI.Sections.lemma_14_3_of_gap]
    (provider ++ [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]) (mods ++ [`Matveev])
  let size' ← checkUnion #[``CandidateI.Sections.lemma_14_3] provider mods
  logInfo m!"Lemma 14.3: closures as stated (unions {size}, {size'})"
