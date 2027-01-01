import CandidateI.Sections.PacketTransfer
import trust.EvLink
import trust.CutLib

/-!
# Article I, Lemma 9.7 and Remark 9.15 with input (a) as the only hypothesis

* `lemma_9_7`: Lemma 9.7 from `CandidateTrust.EvertseInterface` (input (a) of Section 3, Evertse's theorem).
* `noRelations_of_evertse`: `lemma_9_7` discharges the hypothesis of `theorem_9_2_of_noRelations` (Remark 9.15).
* The `run_meta` block fails unless the closures of `lemma_9_7`, `theorem_9_2_of_noRelations`, `lemma_9_13` and of
  Theorem 9.2 (a), (c) (`thin_ac_proved`) avoid the subspace provider and the Matveev development, and unless the
  closures of `thin_ac_proved` and `lemma_9_13` contain neither Lemma 3.3 nor Lemma 9.7 (Remark 9.15).
-/

set_option autoImplicit false
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Trace.PrintedFamilies

namespace CandidateI.Sections

/-- **Lemma 9.7** (No short relations; label `thinnr`): `lemma_9_7_of_ev` with Lemma 3.3 derived from input (a).
Uses: input (a), as the hypothesis `ev`. Difference: none. The threshold for `H` is not effective, as in print. -/
theorem lemma_9_7 (ev : CandidateTrust.EvertseInterface) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt) {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    {τ ν κ : ℕ → ℝ} (h : PrintedChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) :
    let m : ℕ := g + 1
    let Δ : ℝ := 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)
    ∀ σ : ℝ, 0 < σ → σ ≤ Δ ^ 2 / (100 * ((m : ℝ) + 1)) → ∀ᶠ H : ℝ in atTop,
      NoShortRelations σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) :=
  lemma_9_7_of_ev hS (CandidateTrust.EvLink.minimalSums_of_evertse ev S hS) hT pS xt htr hc h hj

/-- `NoRelationsStatement S`, the hypothesis of `theorem_9_2_of_noRelations`, is `lemma_9_7`.
Uses: input (a), as the hypothesis `ev`. -/
theorem noRelations_of_evertse (ev : CandidateTrust.EvertseInterface) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    NoRelationsStatement S := fun _ hT pS _ xt htr _ hc _ _ _ _ h _ hj => lemma_9_7 ev hS hT pS xt htr hc h hj

end CandidateI.Sections

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let bad : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic, `Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let badMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  let size ← checkUnion #[``CandidateI.Sections.lemma_9_7, ``CandidateI.Sections.noRelations_of_evertse,
    ``CandidateI.Sections.theorem_9_2_of_noRelations,
    ``CandidateI.Sections.lemma_9_13, ``CandidateI.Thin.Final.thin_ac_proved] bad badMods
  logInfo m!"Lemma 9.7, Lemma 9.13, Remark 9.15: closures free of the provider and of Matveev (union {size})"
  for n in #[``CandidateI.Thin.Final.thin_ac_proved, ``CandidateI.Sections.lemma_9_13] do
    let cl := unionClosure env #[n]
    for m in #[``CandidateI.Thin.MinimalSumsHypothesis, ``CandidateI.Thin.no_relations,
        ``CandidateI.Sections.NoRelationsStatement] do
      if cl.contains m then throwError "{n} reaches {m}"
  let cl := unionClosure env #[``CandidateI.Sections.theorem_9_2_of_noRelations]
  if cl.contains ``CandidateI.Thin.MinimalSumsHypothesis then
    throwError "theorem_9_2_of_noRelations reaches Lemma 3.3"
  logInfo m!"Theorem 9.2 (a), (c) and Lemma 9.13 use neither Lemma 3.3 nor Lemma 9.7"
