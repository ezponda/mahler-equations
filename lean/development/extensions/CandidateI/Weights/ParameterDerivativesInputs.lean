import CandidateI.Weights.ParameterDerivatives
import CandidateI.Weights.JointSeeds
import trust.PrincipalInputs

/-!
# Corollary 16.11 on input (b), and what Corollaries 16.11 and 16.12 use

`corollary_16_11_of_baker` is `corollary_16_11`, CONDITIONAL on `CandidateTrust.BakerInterface` (input (b) of
Article I, Baker's bound) instead of the formal proof of that bound. The `run_meta` block fails if the closure of
this version, of the second assertion of Corollary 16.11 or of Corollary 16.12 contains a constant of the
subspace provider or of the Matveev library.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI ArticleI.Manuscript

/-- **Corollary 16.11**, both assertions, CONDITIONAL on `BakerInterface` (used in the first one only). -/
theorem corollary_16_11_of_baker (baker : CandidateTrust.BakerInterface) :
    type_of% @corollary_16_11 := by
  intro S hS α nz lt w hw
  exact ⟨first_of_theorem_14_1 (CandidateTrust.PrincipalInputs.theorem_14_1_of_inputs baker) hS α nz lt w hw,
    corollary_16_11_second hS α nz lt w hw⟩

end
end CandidateI.Weights

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateI.Weights.corollary_16_11_of_baker,
      ``CandidateI.Weights.corollary_16_11_second, ``CandidateI.Weights.entire_16_11,
      ``CandidateI.Weights.corollary_16_12]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"closures free of the provider and of Matveev (union {size}); standard axioms"
