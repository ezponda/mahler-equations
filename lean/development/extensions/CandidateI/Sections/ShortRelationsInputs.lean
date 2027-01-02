import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Sections.PacketTransfer
import MahlerEquations.ArticleI.MinimalSums
import ArticleOne.I4DescensoEv

/-!
# Article I, Lemma 9.7 and Remark 9.15 from input (a)

* `lemma_9_7`: Lemma 9.7 from input (a) of Section 3, Evertse's theorem.
* `noRelations_of_evertse`: `lemma_9_7` discharges the hypothesis of `theorem_9_2_of_noRelations` (Remark 9.15).
-/

set_option autoImplicit false
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Trace.PrintedFamilies

namespace CandidateI.Sections

/-- **Lemma 9.7** (No short relations; label `thinnr`): `lemma_9_7_of_ev` with Lemma 3.3 derived from input (a).
Uses: input (a), as the instance argument. Difference: none. The threshold for `H` is not effective, as in print. -/
theorem lemma_9_7 [ExternalInput.Evertse] {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt) {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    {τ ν κ : ℕ → ℝ} (h : PrintedChoice S T pS xt c N τ ν κ) {j : ℕ} (hj : j < N) :
    let m : ℕ := g + 1
    let Δ : ℝ := 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)
    ∀ σ : ℝ, 0 < σ → σ ≤ Δ ^ 2 / (100 * ((m : ℝ) + 1)) → ∀ᶠ H : ℝ in atTop,
      NoShortRelations σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) :=
  lemma_9_7_of_ev hS (MahlerEquations.ArticleI.MinimalSums.statement_of_evertse I4Descenso.arithmetic S hS) hT pS xt htr hc h hj

/-- `NoRelationsStatement S`, the hypothesis of `theorem_9_2_of_noRelations`, is `lemma_9_7`.
Uses: input (a), as the instance argument. -/
theorem noRelations_of_evertse [ExternalInput.Evertse] (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    NoRelationsStatement S := fun _ hT pS _ xt htr _ hc _ _ _ _ h _ hj => lemma_9_7 hS hT pS xt htr hc h hj

end CandidateI.Sections
