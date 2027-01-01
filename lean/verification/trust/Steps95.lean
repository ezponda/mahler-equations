import trust.EvLink
import trust.CutLib
import CandidateI.Thin.ConsEuler

/-!
# Corollary 9.5 (`steps`) (b) of Article I from Evertse's corollary

Agent LT2's `CandidateI.Thin.Cons.steps_printed_ev` (the list `F_{l_i}(z^{n_i})`) and
`steps_printed_euler_ev` (the list `(θ^{j_i} F_{l_i})(z^{n_i})`) prove assertion (b) of Corollary 9.5
from Lemma `ev` (`MinimalSumsHypothesis S` for every finite set of primes `S`, the hypothesis
`hev`). Here Lemma `ev` is discharged by `CandidateTrust.EvLink.minimalSums_of_evertse`, as in
`trust.Thin92`. Each version is the statement of LT2's theorem with `hev` instantiated (`type_of%`).

CONDITIONAL on `EvertseInterface`, input (a) of Section `normal`. The `run_meta` block fails unless
the union of the closures of the two versions contains no constant of the subspace provider and none
of the Matveev library, and each uses only the standard axioms. The other assertions need no input:
`CandidateI.Thin.Cons.steps_printed`, `steps_printed_euler`.
-/

namespace CandidateTrust.Steps95

/-- **Corollary 9.5 (b)**, for the list `F_{l_i}(z^{n_i})`, CONDITIONAL on Evertse's corollary. -/
theorem steps_of_evertse (h : CandidateTrust.EvertseInterface) {m : ℕ} :
    type_of% (@CandidateI.Thin.Cons.steps_printed_ev m
      fun S hS => CandidateTrust.EvLink.minimalSums_of_evertse h S hS) :=
  @CandidateI.Thin.Cons.steps_printed_ev m
    fun S hS => CandidateTrust.EvLink.minimalSums_of_evertse h S hS

/-- **Corollary 9.5 (b)**, for the list `(θ^{j_i} F_{l_i})(z^{n_i})`, CONDITIONAL on Evertse's
corollary. -/
theorem steps_euler_of_evertse (h : CandidateTrust.EvertseInterface) {m : ℕ} :
    type_of% (@CandidateI.Thin.Cons.steps_printed_euler_ev m
      fun S hS => CandidateTrust.EvLink.minimalSums_of_evertse h S hS) :=
  @CandidateI.Thin.Cons.steps_printed_euler_ev m
    fun S hS => CandidateTrust.EvLink.minimalSums_of_evertse h S hS

end CandidateTrust.Steps95

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateTrust.Steps95.steps_of_evertse,
      ``CandidateTrust.Steps95.steps_euler_of_evertse]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"STEPS95 closures free of the provider and of Matveev (union {size}); standard axioms"
