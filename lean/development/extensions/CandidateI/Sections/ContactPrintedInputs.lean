import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Sections.ContactPrinted
import ArticleOne.I4DispersaLogInput
import ArticleOne.Endpoints

/-!
# Article I, Lemma 14.3 (`sp:contact`), from input (b)

* `lemma_14_3`: the lemma, from input (b).
-/

set_option autoImplicit false
open ArticleI I4Dispersa

namespace CandidateI.Sections

variable {S : Alphabet}

/-- **Lemma 14.3** (Contact for sections of a sparse series; label `sp:contact`), with the constant `C ≥ 1` of (sp:gap),
which depends only on `S`. Uses: input (b). -/
theorem lemma_14_3 [ExternalInput.Logarithms] (hs : PrimeSet S) :
    ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ ContactStatement hs C :=
  lemma_14_3_of_logs hs (Port103.realQ _ hs)

end CandidateI.Sections
