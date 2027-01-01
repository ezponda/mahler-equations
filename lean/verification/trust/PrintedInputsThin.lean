import trust.PrintedInputs
import CandidateI.Thin.ConsPrinted

/-!
# Corollaries 2.5, 2.6 and 16.2 in the case of Theorem 9.2 on the inputs of Section 3

Agent LT2's `CandidateI.Thin.Cons.liftdegree_cases` and `homlift_cases` (the four printed cases
of Corollaries 2.5 and 2.6) go through `CandidateI.NamedCompositions.liftdegree_printed`, whose
closure reaches the subspace provider and the Matveev port. `liftdegree_cases_of_inputs` and
`homlift_cases_of_inputs` are their versions CONDITIONAL on `EvertseInterface` and
`BakerInterface` (through `CandidateTrust.PrintedInputs.liftdegree_of_inputs`). Kept apart from
`trust.PrintedInputs` because the `Cons` modules belong to another agent.

The `run_meta` block fails unless the closures of the two versions reach neither development and
use only the standard axioms. It also reports, for the theorems of the `Cons` modules with the
case of Theorem 9.2 (`sublists_of_finiteTrace`, `firstpowers_thin_case`, `liftdegree_thin_case`,
`homlift_thin_case`), whether their closures reach either development.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Base I4Base.Run102
open scoped Classical Polynomial

namespace CandidateTrust.PrintedInputsThin

variable {I : Type} [Fintype I]

/-- **Corollary 2.5, four printed cases**, CONDITIONAL on `EvertseInterface` and
`BakerInterface`: the statement of `CandidateI.Thin.Cons.liftdegree_cases`. -/
theorem liftdegree_cases_of_inputs (ev : CandidateTrust.EvertseInterface)
    (baker : CandidateTrust.BakerInterface) (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), (CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
        (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ CandidateI.Thin.Cons.FiniteTraceFamily f) →
        B.LiftsAt a ha := by
  obtain ⟨J, inst, B, h⟩ := CandidateTrust.PrintedInputs.liftdegree_of_inputs ev baker f hf
  refine ⟨J, inst, B, fun a ha hyp => h a ha ?_⟩
  rcases hyp with two | mark | poly | ft
  · exact Or.inl two
  · exact Or.inr (Or.inl mark)
  · exact Or.inr (Or.inr (Or.inl poly))
  · exact Or.inr (Or.inr (Or.inr (CandidateI.Thin.Cons.sublists_of_finiteTrace ft ha)))

/-- **Corollary 2.6, four printed cases**, CONDITIONAL on `EvertseInterface` and
`BakerInterface`: the statement of `CandidateI.Thin.Cons.homlift_cases`. -/
theorem homlift_cases_of_inputs (ev : CandidateTrust.EvertseInterface)
    (baker : CandidateTrust.BakerInterface) (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a)
    (hyp : CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
      (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ CandidateI.Thin.Cons.FiniteTraceFamily f)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  refine CandidateTrust.PrintedInputs.homlift_of_inputs ev baker f hf a ha ?_ P d hom rel
  rcases hyp with two | mark | poly | ft
  · exact Or.inl two
  · exact Or.inr (Or.inl mark)
  · exact Or.inr (Or.inr (Or.inl poly))
  · exact Or.inr (Or.inr (Or.inr (CandidateI.Thin.Cons.sublists_of_finiteTrace ft ha)))

end CandidateTrust.PrintedInputsThin

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let bad : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic, `Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let badMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  let size ← checkUnion #[``CandidateTrust.PrintedInputsThin.liftdegree_cases_of_inputs,
    ``CandidateTrust.PrintedInputsThin.homlift_cases_of_inputs] bad badMods
  logInfo m!"PRINTEDINPUTSTHIN versions free of the provider and of Matveev (union {size}); standard axioms"
  let provNames : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic]
  let matNames : List Name := [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  for n in #[``CandidateI.Thin.Cons.sublists_of_finiteTrace,
      ``CandidateI.Thin.Cons.firstpowers_thin_case, ``CandidateI.Thin.Cons.liftdegree_thin_case,
      ``CandidateI.Thin.Cons.homlift_thin_case, ``CandidateI.Thin.Cons.liftdegree_cases,
      ``CandidateI.Thin.Cons.homlift_cases] do
    let cl := unionClosure env #[n]
    let inMods (ms : List Name) : Bool := cl.toList.any fun c =>
      match moduleOf? env c with
      | some m => ms.any (·.isPrefixOf m)
      | none => false
    let prov := provNames.any cl.contains || inMods [`P, `Q, `Statements.EffectiveSubspaceProved]
    let mat := matNames.any cl.contains || inMods [`Matveev]
    logInfo m!"LD3CHECK {n} closure={cl.size} provider={prov} matveev={mat}"
