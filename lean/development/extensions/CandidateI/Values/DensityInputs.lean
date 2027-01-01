import CandidateI.Values.DensityConstant
import trust.PrintedInputs

/-!
# Article I, Section 6, "How much density is sufficient": the strict covers, on input (a)

`strict_cover_scales`: under the hypotheses of Theorem 6.3, (shifts) holds at arbitrarily large scales with the density
`(1 + 2·3^k)⁻¹` for all `d, J`, `k` the number of regions. This is "a positive constant independent of `d, J`" for the
first of the two constructions, and it supplies the hypothesis of `CandidateI.Values.independent_of_constant`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective Finset Real
open scoped Classical

namespace CandidateI.Values

/-- **Section 6, "a positive constant independent of `d, J`"**, for the construction of Theorem 6.3.
Uses: input (a), as the hypothesis `ev`. Difference: none. -/
theorem strict_cover_scales (ev : CandidateTrust.EvertseInterface) {S : Alphabet} {L : Labels} {I : Type}
    [Fintype I] (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (cnd : ∀ l : L, ∀ h : ArticleI.Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) :
    0 < density (3 ^ Fintype.card ι) ∧
      ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J (density (3 ^ Fintype.card ι)) :=
  ⟨by unfold density; positivity, fun d J => largeScales_of_printed
    (CandidateTrust.PrintedInputs.shifts_of_evertse (f := fun i => I4Base.Operators.action hS (B i)) ev hS B reg
      (fun _ => rfl) cnd pb le strict cov d J)⟩

end CandidateI.Values

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateI.Values.strict_cover_scales]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"Strict covers: closure free of the provider and of Matveev (union {size})"
