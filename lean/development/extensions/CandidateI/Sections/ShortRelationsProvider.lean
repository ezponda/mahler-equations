import CandidateI.Sections.ShortRelationsInputs
import ArticleOne.I4DescensoEv

/-!
# Article I, Lemma 9.7 (`thinnr`) with the imported subspace theorem

`lemma_9_7_closed` is `lemma_9_7` with its hypothesis, input (a), proved from the effective subspace theorem of project 11
(`I4Descenso.arithmetic`), as `CandidateTrust.Thin92Provider` does for Theorem 9.2. It has no hypothesis beyond the printed ones, but it
REACHES THE IMPORTED PROVIDER, which nobody in this project has reviewed. The version to cite is `lemma_9_7`, over the published statement.
-/

set_option autoImplicit false
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Trace.PrintedFamilies

namespace CandidateI.Sections

/-- **Lemma 9.7** (No short relations; label `thinnr`), without the hypothesis for input (a).
Uses: input (a), proved from the imported subspace theorem. Difference: none. The threshold for `H` is not effective, as in print. -/
theorem lemma_9_7_closed {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt) {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    {τ ν κ : ℕ → ℝ} (h : PrintedChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) :
    let m : ℕ := g + 1
    let Δ : ℝ := 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)
    ∀ σ : ℝ, 0 < σ → σ ≤ Δ ^ 2 / (100 * ((m : ℝ) + 1)) → ∀ᶠ H : ℝ in atTop,
      NoShortRelations σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) :=
  lemma_9_7 (CandidateTrust.evertse_of_subspace I4Descenso.arithmetic) hS hT pS xt htr hc h hj

/-- The statement is that of `lemma_9_7` without its first hypothesis. -/
example (ev : CandidateTrust.EvertseInterface) : type_of% @lemma_9_7_closed := @lemma_9_7 ev

end CandidateI.Sections
