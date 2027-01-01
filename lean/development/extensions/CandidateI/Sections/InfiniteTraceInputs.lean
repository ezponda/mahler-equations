import CandidateI.Sections.InfiniteTrace
import CandidateI.Sections.PolynomialApproximation
import trust.PrintedInputs

/-!
# Article I, Sections 8 and 17: two remarks on input (a) as the only hypothesis

* `conjectureC_of_extension_of_evertse`: an implication between open statements, neither of them proved: an unrestricted
  extension of Theorem 9.2 implies Conjecture C.
* `approximation_of_evertse`: the polynomial approximation exponent at fixed degree under a strict cover.
The `run_meta` block fails unless both closures avoid the subspace provider and the Matveev development.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base.Operators Finset

namespace CandidateI.Sections

/-- The rank formula under a strict cover (Theorem 6.3), from input (a). -/
theorem strictCoverRank_of_evertse (ev : CandidateTrust.EvertseInterface) : StrictCoverRank := by
  rintro S hs L I _ A reg cnd ⟨ι, _, b, pb, le, strict, cov⟩ α nz lt
  exact rankEquality_of_specializes (CandidateTrust.PrintedInputs.paircones_of_evertse ev hs
    ⟨nz, lt⟩ A reg (fun _ => rfl) cnd pb le strict cov)

/-- An implication between two open statements; neither Conjecture C nor the extension is proved.
**Section 17, open case (5)**: an unrestricted extension of Theorem 9.2, for rank in the complex disc, would settle
Conjecture C. Uses: input (a), as the hypothesis `ev` (through Theorem 6.3). -/
theorem conjectureC_of_extension_of_evertse (ev : CandidateTrust.EvertseInterface)
    (ext : UnrestrictedExtension) : ConjectureC :=
  conjectureC_of_extension (strictCoverRank_of_evertse ev) ext

/-- **Section 8, "Approximation at fixed degree"**: for a symbol `B` whose support has a strict cover and `α` in the
punctured complex disc with `F_B(α)` transcendental, for every `u` there is `κ` such that
`|R(F_B(α))| ≥ (2 + ‖R‖_∞)^{-κ}` for every nonzero `R ∈ ℤ[Y]` of degree at most `u`.
Uses: input (a), as the hypothesis `ev` (through Theorem 8.1). Difference: none. -/
theorem approximation_of_evertse (ev : CandidateTrust.EvertseInterface) {S : Alphabet}
    (hs : PrimeSet S) {L : Labels} (B : L → RowRing S) (reg : ∀ j, RegularOperator S (B j))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    (cover : StrictCover fun _ : Unit => B) {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let y : ℂ := ∑' n, embed (PowerSeries.coeff n (action hs B)) * embed α ^ n
    Transcendental ℚ y → ∀ u : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ u →
      (2 + (supNorm R : ℝ)) ^ (-κ) ≤ ‖Polynomial.aeval y R‖ := by
  intro y tr
  obtain ⟨ι, _, b, pb, le, strict, cov⟩ := cover
  obtain ⟨val, bound⟩ := CandidateTrust.PrintedInputs.strictLocal_of_evertse ev (f := fun _ => action hs B)
    hs (fun _ : Unit => B) (fun _ j => reg j) (fun _ => rfl) cnd pb le strict cov
    CandidateI.Thin.Cons.placeQ CandidateI.Thin.Cons.embedQ nz lt
  exact approximation_of_strictLocal bound (val ()).1.tsum_eq.symm tr

end CandidateI.Sections

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let bad : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic, `Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let badMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  let size ← checkUnion #[``CandidateI.Sections.conjectureC_of_extension_of_evertse,
    ``CandidateI.Sections.approximation_of_evertse, ``CandidateI.Sections.infinite_trace] bad badMods
  logInfo m!"Sections 8 and 17: closures free of the provider and of Matveev (union {size})"
