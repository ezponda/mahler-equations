import trust.PrintedB
import ArticleOne.InputB104

/-!
# `PrintedInputB` is the statement of the stable `InputB104.inputB`

Checked by `rfl`. This module imports the Matveev library (through
`ArticleOne.InputB104`); `trust.PrintedB` does not.
-/

/-- The interface is, definitionally, the statement proved by `InputB104.inputB`. -/
example : CandidateTrust.PrintedInputB = type_of% @InputB104.inputB := rfl

/-- So the stable layer proves the interface (through `Matveev.matveev_real`). -/
theorem CandidateTrust.printedInputB_proved : CandidateTrust.PrintedInputB := @InputB104.inputB
