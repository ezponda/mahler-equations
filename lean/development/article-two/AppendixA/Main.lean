import AppendixA.Cut.Estimate
import AppendixA.HilbertLower.Lower
import AppendixA.HilbertUpper.Upper
import AppendixA.Separation
import AppendixA.Compare.Statement
import AppendixA.LogForm

/-!
# Run 192 · Theorem A.1 of Article II without premises

`II-R10-rc2`, `papers/II/paper/mult.tex` 27–58. Explicit form: `A163.Cut192.estimate_of` (192, a copy of 163) with
the Kollár-free cut `A192.cutStatement` (192), `A165.separation` (165),
`A167.compareStatement` (167), `A173.hilbertUpper` (173) and `A186.hilbertLower` (186).
Logarithmic form: `A152.log_of_explicit` (152). The statements are those of 152.
-/

namespace A192

open A152 A165 A167 A173 A186

universe u

/-- **Theorem A.1, explicit form** (mult.tex 27–51). -/
theorem estimate {E : Type*} [Field E] [IsAlgClosed E] : MultiplicityEstimate (E := E) :=
  A163.Cut192.estimate_of (fun _ => cutStatement)
    (fun t => separation (hilbertUpper E (Option (Fin t))) (hilbertLower E (Option (Fin t))))
    (compareStatement E)

/-- **Theorem A.1, logarithmic form** (mult.tex 53–58). -/
theorem estimateLog : MultiplicityEstimateLog.{u} :=
  log_of_explicit fun _ _ _ => estimate

end A192
