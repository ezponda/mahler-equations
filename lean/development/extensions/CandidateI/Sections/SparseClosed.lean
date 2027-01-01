import CandidateI.Printed.SparseContact
import ArticleOne.I4BaseNoRelation

/-!
# Article I, Section 14: the ratio estimate and the first coefficient, with input (b) supplied

* `sparse_ratio`: the estimate `#{n ∈ Ω_λ : log n ∈ I}/#Ω_λ ≤ m^{-δ/2 + o(1)}` in the proof of Lemma 14.3, for every
  section basis, together with the contact statement for the same prime and residue field.
  `CandidateI.Sections.SparseRatio` has the estimate for every `0 < δ < 1/(5(C+1))`.
* `first_coefficient`: the last conclusion of "The first coefficient", over `E`: no nonzero polynomial over `E` vanishes
  at the values `ξ`. The estimates of that passage are not stated.
Both use input (b) through the Matveev development; the versions `_of_logs` take the bound for linear forms in
logarithms as a hypothesis.
-/

set_option autoImplicit false
open ArticleI I4Dispersa I4Base.Moduli I4Base.Reduction Finset Filter
open scoped Classical

namespace CandidateI.Sections

variable {S : Alphabet} {E ι : Type} [Field E] [NumberField E] [Fintype ι] {B : ι → MvPowerSeries S E}

theorem sparse_ratio_of_logs (logs : LogInput S) (hs : PrimeSet S) {p₀ : ℕ}
    (D : MvPolynomial S E) (hD : D.coeff 0 = 1)
    (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N)
    (ind : IndependentClasses B) :
    ∃ (w : Model B) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ s : Scheme S p₀,
      w.ContactAndPrintedRatio s δ := by
  obtain ⟨w⟩ := model D hD B clear
  obtain ⟨A, X, ha, logs⟩ := logs
  obtain ⟨M, hM⟩ := (Set.finite_range fun i : S => Real.log (primes S i)).bddAbove
  refine ⟨w, 1 / 5 / ((⌈2 * A⌉₊ : ℝ) + 2), by positivity, fun δ pδ small s => ?_⟩
  exact w.contactAndPrintedRatioOnScheme s hs logs ha (Nat.le_ceil _) (le_max_left 0 M)
    (fun i => (hM ⟨i, rfl⟩).trans (le_max_right _ M)) pδ ((le_div_iff₀ (by positivity)).mp small) ind

/-- **Proof of Lemma 14.3, the ratio estimate.** Uses: input (b), through the Matveev development.
Difference: `o(1)` is an arbitrary `η > 0` for large `m`; `δ ≤ δ₀` for some `δ₀ > 0` depending on `S`. -/
theorem sparse_ratio (hs : PrimeSet S) {p₀ : ℕ} (D : MvPolynomial S E) (hD : D.coeff 0 = 1)
    (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N)
    (ind : IndependentClasses B) :
    ∃ (w : Model B) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ s : Scheme S p₀,
      w.ContactAndPrintedRatio s δ :=
  sparse_ratio_of_logs (logInput_fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs)
    hs D hD clear ind

/-- **Section 14, "The first coefficient"**, the last conclusion only: no nonzero polynomial over `E` vanishes at the
values `ξ_j = β_j + ∑_s c_j(s) α^s` of a list of symbols with independent classes.
Uses: input (b), through the Matveev development; `CandidateTrust.LogLink.noRelation_of_printedInputB` is the version
from input (b) as printed.
Difference: partial. The statement does not contain the steps of the passage: the exponents of `Z` lie in `mℤ` and
`w ≤ N/2`; the bounds for `house(z_i)` and `D_Z`; the lower bound for `|z_w|`; `|α^{-w} Z(α) - z_w| = o(|z_w|)`; the
lower bounds for `|Z(α)|` and `log|A(ξ)|`; the passage from `E` to `K`. -/
theorem first_coefficient [Nonempty ι] (hs : PrimeSet S) (D : MvPolynomial S E) (hD : D.coeff 0 = 1)
    (clear : ∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N)
    (ind : IndependentClasses B) {τ : E →+* ℂ} {α : E} (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : ι → E)
    (F : MvPolynomial ι E) (ne : F ≠ 0) :
    MvPolynomial.eval₂Hom τ (I4Base.Reduction.xi B τ α β) F ≠ 0 := by
  obtain ⟨w⟩ := model D hD B clear
  exact I4Base.First.noRelation w hs
    (logInput_fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs) ind nz disc β F ne

end CandidateI.Sections
