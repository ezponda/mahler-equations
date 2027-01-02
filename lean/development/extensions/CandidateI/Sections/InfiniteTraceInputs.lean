import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Sections.InfiniteTrace
import CandidateI.Sections.PolynomialApproximation
import CandidateI.PairconesPrinted

/-!
# Article I, Sections 8 and 17: two remarks that use input (a)

* `conjectureC_of_extension_of_evertse`: an implication between open statements, neither of them proved: an unrestricted
  extension of Theorem 9.2 implies Conjecture C.
* `approximation_of_evertse`: the polynomial approximation exponent at fixed degree under a strict cover.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base.Operators Finset

namespace CandidateI.Sections

/-- The rank formula under a strict cover (Theorem 6.3), from input (a). -/
theorem strictCoverRank_of_evertse [ExternalInput.Evertse] : StrictCoverRank := by
  rintro S hs L I _ A reg cnd ⟨ι, _, b, pb, le, strict, cov⟩ α nz lt
  exact rankEquality_of_specializes (PairconesPrinted.paircones_printed hs
    ⟨nz, lt⟩ A reg (fun _ => rfl) cnd pb le strict cov)

/-- An implication between two open statements; neither Conjecture C nor the extension is proved.
**Section 17, open case (5)**: an unrestricted extension of Theorem 9.2, for rank in the complex disc, would settle
Conjecture C. Uses: input (a), as the instance argument (through Theorem 6.3). -/
theorem conjectureC_of_extension_of_evertse [ExternalInput.Evertse] (ext : UnrestrictedExtension) : ConjectureC :=
  conjectureC_of_extension strictCoverRank_of_evertse ext

/-- **Section 8, "Approximation at fixed degree"**: for a symbol `B` whose support has a strict cover and `α` in the
punctured complex disc with `F_B(α)` transcendental, for every `u` there is `κ` such that
`|R(F_B(α))| ≥ (2 + ‖R‖_∞)^{-κ}` for every nonzero `R ∈ ℤ[Y]` of degree at most `u`.
Uses: input (a), as the instance argument (through Theorem 8.1). Difference: none. -/
theorem approximation_of_evertse [ExternalInput.Evertse] {S : Alphabet}
    (hs : PrimeSet S) {L : Labels} (B : L → RowRing S) (reg : ∀ j, RegularOperator S (B j))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    (cover : StrictCover fun _ : Unit => B) {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let y : ℂ := ∑' n, embed (PowerSeries.coeff n (action hs B)) * embed α ^ n
    Transcendental ℚ y → ∀ u : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ u →
      (2 + (supNorm R : ℝ)) ^ (-κ) ≤ ‖Polynomial.aeval y R‖ := by
  intro y tr
  obtain ⟨ι, _, b, pb, le, strict, cov⟩ := cover
  obtain ⟨val, bound⟩ := PairconesPrinted.strictLocal_printed (f := fun _ => action hs B)
    hs (fun _ : Unit => B) (fun _ j => reg j) (fun _ => rfl) cnd pb le strict cov
    CandidateI.Thin.Cons.placeQ CandidateI.Thin.Cons.embedQ nz lt
  exact approximation_of_strictLocal bound (val ()).1.tsum_eq.symm tr

end CandidateI.Sections
