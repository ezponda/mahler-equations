import trust.EvLink
import CandidateI.Thin.ThinPhase

/-!
# The route of Theorem `thin`(b) of the candidate from Evertse's corollary

`CandidateI.Thin.Fam.phases_packets_ev` is conditional on `MinimalSumsHypothesis S` (Lemma `ev`).
Here that hypothesis is discharged by `CandidateTrust.EvLink.minimalSums_of_evertse`, so the
theorem holds for every finite set of primes under `CandidateTrust.EvertseInterface`.

CONDITIONAL on `EvertseInterface`; this module imports neither the subspace provider nor the
Matveev library. Kept apart from `trust.EvLink` because `CandidateI.Thin.ThinPhase` is still being
edited by its owner: if its statement changes, only this module needs updating.
-/

namespace CandidateTrust.EvLinkThin

open Filter Topology Real CandidateI.Thin CandidateI.Thin.Fam

/-- `phases_packets_ev` with Lemma `ev` discharged, CONDITIONAL on `EvertseInterface`. -/
theorem phases_packets_of_evertse (h : CandidateTrust.EvertseInterface) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
    (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    (hN : 0 < N) {τ ν κ : ℕ → ℝ} (hF : FamChoice S T pS xt c N τ ν κ) {q : ℕ} (hq : 0 < q)
    {J : ℝ} (hJ : 0 < J) {σ η : ℝ} {L : ℕ} (hσ : 0 < σ)
    (hσΔ : ∀ j < N, σ ≤ (1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)) ^ 2 /
      (100 * (((g + 1 : ℕ) : ℝ) + 1)))
    (hη : 0 < η) (hη' : η < 1 / 10) (hNL : (400 * (4 * L + 1) * q / η) ^ 2 ≤ N) :
    ∀ᶠ H : ℝ in atTop,
      ∃ P : Finset ℕ, (∀ j ∈ P, (j : ℝ) ≤ H) ∧
        9 / (672 * q * ⌈200 * π * q / η⌉₊) * H / scaleG H ≤ (P.card : ℝ) ∧
        ∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums (wit S T J H) L, ∀ n' ∈ Sums (wit S T J H) L,
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
            (q : ℤ) ∣ (n : ℤ) - n' ∧
            (n ∈ Sums (clean S T pS q c J H) L → n' ∈ Sums (clean S T pS q c J H) L →
              j + n = j' + n') :=
  phases_packets_ev S hS hT pS xt htr (CandidateTrust.EvLink.minimalSums_of_evertse h S hS) hc hN
    hF hq hJ hσ hσΔ hη hη' hNL

end CandidateTrust.EvLinkThin
