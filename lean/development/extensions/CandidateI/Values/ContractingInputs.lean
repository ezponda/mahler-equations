import CandidateI.Values.Contracting
import trust.OrbitInputs

/-!
# Article I, the example `3/2` after Corollary 17.3, on input (a)

`threeHalves_rank_of_evertse` is `CandidateI.Values.threeHalves_rank` with input (a), Evertse's theorem in the form of
`trust/Interfaces.lean`, as the hypothesis `ev`, in place of the imported proof of the subspace theorem.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript NumberField I4Descenso I4Base.Operators
open scoped Classical

namespace CandidateI.Values

/-- **"`3/2` contracts only at `3`, so the rank formula holds at the `3`-adic place for every finite prime set and every
list"** (after Corollary 17.3).
Uses: input (a), as the hypothesis `ev`. Difference: none. -/
theorem threeHalves_rank_of_evertse (ev : CandidateTrust.EvertseInterface) (v : Place ℚ)
    (σ : K →+* evaluationField v) :
    (‖σ (3 / 2)‖ < 1 ↔ ∃ w : FinitePlace ℚ, v = .inr w ∧ w 3 < 1) ∧
    (‖σ (3 / 2)‖ < 1 → ∀ (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
      (B : I → L → RowRing S), (∀ i j, RegularOperator S (B i j)) →
      let _ := σ.toAlgebra
      ∃ y : I → evaluationField v,
        (∀ i, I4Contacto.Absolute σ (σ (3 / 2)) (action hS (B i)) (y i)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (I4Base.Operators.classRank B : Cardinal) ∧
        RingHom.ker (MvPolynomial.aeval y :
            MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span (Thin.Final.idealForms B (3 / 2))) := by
  have iff := threeHalves_image v σ
  refine ⟨iff, fun lt S hS L I _ B reg => ?_⟩
  obtain ⟨w, rfl, h3⟩ := iff.mp lt
  exact CandidateTrust.OrbitInputs.threeHalves_of_evertse ev w h3 σ S hS L I B reg

end CandidateI.Values

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateI.Values.threeHalves_rank_of_evertse]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"Example 3/2: closure free of the provider and of Matveev (union {size})"
