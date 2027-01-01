import trust.MinimalSums
import CandidateI.Thin.NoRelations

/-!
# Lemma `ev` of the candidate from Evertse's corollary

`CandidateI.Thin.MinimalSumsHypothesis` (candidate Lemma `ev`) is the statement copied in
`trust.MinimalSums` as `CandidateTrust.MinimalSums.Statement`; the identification is definitional.
Hence Lemma `thinnr` of the candidate (`CandidateI.Thin.no_relations`) holds for every finite set
of primes under `CandidateTrust.EvertseInterface` (Evertse 1984, Cor. 1).

Both theorems are CONDITIONAL on `EvertseInterface`; neither module imports the subspace provider
or the Matveev library.
-/

namespace CandidateTrust.EvLink

open Filter

/-- The copy in `trust.MinimalSums` is the candidate's hypothesis. -/
theorem statement_eq (S : Finset ℕ) :
    CandidateTrust.MinimalSums.Statement S = CandidateI.Thin.MinimalSumsHypothesis S := rfl

/-- Candidate Lemma `ev`, CONDITIONAL on `EvertseInterface`. -/
theorem minimalSums_of_evertse (h : CandidateTrust.EvertseInterface) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : CandidateI.Thin.MinimalSumsHypothesis S :=
  CandidateTrust.MinimalSums.statement_of_evertse h S hS

/-- Candidate Lemma `thinnr`, CONDITIONAL on `EvertseInterface` (the hypothesis `hev` of
`CandidateI.Thin.no_relations` discharged). -/
theorem no_relations_of_evertse (h : CandidateTrust.EvertseInterface) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    {m : ℕ} {Δ σ cS : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) (hσΔ : σ ≤ Δ ^ 2 / (100 * (m + 1)))
    (hcS : 1 ≤ cS) (β : Fin m → ℝ) (hβ : ∀ i, Δ ≤ β i) (hβ1 : ∀ i, β i ≤ 1)
    (hsum : ∑ i, (1 - β i) = 1 - Δ) (D : ℝ → Fin m → ℕ)
    (hDlow : ∀ H, 1 ≤ H → ∀ i, H ^ β i / cS ≤ D H i) (hDpos : ∀ H i, 0 < D H i)
    (hb : ∀ H i, CandidateI.Thin.bS S (D H i : ℤ) = 1) :
    ∀ᶠ H in atTop, ∀ x : Fin m → ℤ, (∀ i, (D H i : ℤ) ∣ x i) →
      (∀ i, |(x i : ℝ)| ≤ H ^ (1 + 3 * σ)) →
      (∑ i, x i) ≠ 0 → H ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)| :=
  CandidateI.Thin.no_relations S hS (minimalSums_of_evertse h S hS) hΔ hσ hσΔ hcS β hβ hβ1 hsum
    D hDlow hDpos hb

end CandidateTrust.EvLink
