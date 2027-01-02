import MahlerEquations.ArticleI.Results
import MahlerEquations.ArticleI.PublishedInputs

/-!
# Article I: names of earlier versions

A file written for an earlier version of this project can still use these names. Lean then shows the present name in a warning.
In the exports with the supplement, `finite_trace_linear_bound_unconditional` is at the end of `Supplement.lean`.
-/

set_option autoImplicit false

namespace MahlerEquations.ArticleI

@[deprecated (since := "2027-01-01")] alias dim_iff_lcm := span_eq_span_lcm

@[deprecated (since := "2027-01-01")] alias dim_iff_equations := dim_of_equations

/-- The form of input (a) that the proofs use is the printed one. It is now the class whose only field is the printed statement. -/
@[deprecated ExternalInput.Evertse (since := "2027-01-01")]
theorem evertseCorollary_iff : EvertseCorollary ↔ ExternalInput.Evertse := ⟨fun a => ⟨a⟩, fun h => h.out⟩

/-- The form of input (b) that the proofs use is the printed one. It is now the class whose only field is the printed statement. -/
@[deprecated ExternalInput.Logarithms (since := "2027-01-01")]
theorem logarithmBound_iff : LogarithmBound ↔ ExternalInput.Logarithms := ⟨fun b => ⟨b⟩, fun h => h.out⟩

end MahlerEquations.ArticleI
