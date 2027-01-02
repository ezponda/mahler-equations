import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Sections.SparseRatio
import CandidateI.Sections.ContactPrintedInputs

/-!
# Article I, Section 14: the concentration bound (sp:ratio), from input (b)

* `ratio_bound`: from input (b).
-/

set_option autoImplicit false
open ArticleI I4Dispersa

namespace CandidateI.Sections

variable {S : Alphabet}

/-- **Proof of Lemma 14.3, the concentration bound (sp:ratio)**, for every `0 < δ < 1/(5(C+1))`, with the constant `C ≥ 1`
of (sp:gap), which depends only on `S`. Uses: input (b). -/
theorem ratio_bound [ExternalInput.Logarithms] (hs : PrimeSet S) : ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ RatioStatement S C :=
  ratio_of_logs hs (Port103.realQ _ hs)

end CandidateI.Sections
