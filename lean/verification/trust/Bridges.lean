import trust.CutMatveev
import trust.InputB

/-!
# Hand-written bridge for the one theorem the automatic Matveev cut leaves at Matveev's level

`I6bA2.opening (mat : MatveevRealQ) : OpeningTheorem` passes `mat` to `openingBranchwise` inside
the third alternative of a disjunction (`PolynomialCase f ∧ MatveevRealQ`), so the term rewriting
of `trust.CutMatveev` (which replaces `weaken`-style uses of the hypothesis) cannot remove it:
`CandidateTrust.Matveev.Port103.opening` keeps the full Matveev statement. The printed proof uses
Matveev only through Theorem A(3) (`I4R4Final.third`), whose Baker version
`CandidateTrust.CutM3.I4R4Final.third` the cut produces. The proof of `openingBranchwise` is
repeated here with that version.

`CandidateTrust.Bridge.opening` is CONDITIONAL on `CandidateTrust.BakerInterface`.
-/

namespace CandidateTrust.Bridge
open ArticleI I4Base I4ExternalInputs
open scoped Classical

/-- **CONDITIONAL on `BakerInterface`.** The opening theorem of I-R6b (`Port103.opening`). -/
theorem opening (baker : CandidateTrust.BakerInterface) : I6bA2.OpeningTheorem := by
  intro I _ f a ha sol casesA
  rcases casesA with ⟨S, hs, hsize, hf⟩ | he | hf
  · exact I4R4Final.first S hs hsize a ha I f hf
  · exact I6bA2.second I f a ha he sol
  · exact varyingPolynomial (CandidateTrust.CutM3.I4R4Final.third baker) ha f hf

/-- The bridge has the statement of the stable endpoint. -/
example : (∀ _ : CandidateTrust.BakerInterface, type_of% Port103.opening) :=
  fun baker => opening baker

/-- `trust.InputB` proves input (b) with the statement of `InputB104.inputB`. -/
example : (∀ _ : CandidateTrust.BakerInterface, type_of% @InputB104.inputB) :=
  fun baker => @CandidateTrust.InputB.inputB_of_baker baker

end CandidateTrust.Bridge

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateTrust.Bridge.opening]
    [``Matveev.matveev_real, ``Matveev.matveev, ``Port103.provider, ``Port103.realQ] [`Matveev]
  logInfo m!"CUTRESULT Port103.opening level=baker theorem=CandidateTrust.Bridge.opening closure={size}"
  let size2 ← checkUnion #[``CandidateTrust.InputB.inputB_of_baker]
    [``Matveev.matveev_real, ``Matveev.matveev, ``Port103.provider, ``Port103.realQ] [`Matveev]
  logInfo m!"CUTRESULT InputB104.inputB level=baker theorem=CandidateTrust.InputB.inputB_of_baker closure={size2}"
