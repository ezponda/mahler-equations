import trust.SparsePlaceInputs
import trust.CutSubspace
import CandidateI.GridConvex

/-!
# Proposition 16.1 (general symbol, every contracting place, ideal by rows) on the inputs

Two theorems of `CandidateI.GridConvex` use an external input:

* `CandidateI.GridConvex.grid_convex_iota` (only the entry at `ι` is nonzero) uses input (b) through
  `CandidateI.SparsePlace.placeOfRealQ Port103.realQ`.
  `CandidateTrust.GridInputs.grid_convex_iota_of_baker` has the same statement (`type_of%`),
  CONDITIONAL on `CandidateTrust.BakerInterface`. The proof is that of
  `CandidateI.GridConvex.grid_convex_iotaOfRealQ`, with `placeOfRealQ mat` replaced by
  `CandidateTrust.SparsePlaceInputs.place_logs (logsOfBaker baker)`.
* `CandidateI.GridConvex.grid_convex_marked` (under (PS)) uses input (a) through
  `I4Base.markedAtPoint`. `CandidateTrust.GridInputs.grid_convex_marked_of_evertse` has the same
  statement, CONDITIONAL on `CandidateTrust.EvertseInterface`. The proof is the same, with
  `markedAtPoint` replaced by its cut version `CandidateTrust.Evertse.I4Base.markedAtPoint`.

The `run_meta` block fails unless the union of the closures of the two versions contains no
constant of the subspace provider and none of the Matveev library, and each uses only the standard
axioms. The report block gives the flags of the two theorems and of the two versions.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Base I4Base.Operators Finset
open CandidateI.Thin.Final CandidateI.Thin.Cons CandidateI.BridgeGrid
open BetaI
open scoped Classical

namespace CandidateI.GridConvex
noncomputable section

/-- **Proposition 16.1, values at every contracting place, second case**, CONDITIONAL on
`BakerInterface`: the statement of `CandidateI.GridConvex.grid_convex_iota`. -/
theorem _root_.CandidateTrust.GridInputs.grid_convex_iota_of_baker
    (baker : CandidateTrust.BakerInterface) :
    type_of% @CandidateI.GridConvex.grid_convex_iota := by
  intro S L C U D A B hs u num red sat sub iota E _ _ v φ α nz lt
  have w := vectorData hs u num red
  refine conclusion_of_spec sat sub w φ lt fun W => ?_
  refine CandidateTrust.SparsePlaceInputs.place_logs (CandidateTrust.SparsePlaceInputs.logsOfBaker baker)
    hs (fun a => ?_) v φ nz lt
  rw [← gridList_action]
  refine PowersCases.polynomialSolution_iota hs (gridList W B a) D w.nonzero (fun j => ?_)
    fun j hj => by rw [gridList, iota j hj, mul_zero]
  refine ⟨MvPolynomial.monomial a.val 1 * A j, ?_⟩
  simp only [gridList]
  rw [mul_left_comm, num j, MvPolynomial.coe_mul, MvPolynomial.coe_monomial]

/-- **Proposition 16.1, values under the Pisot-Salem condition**, CONDITIONAL on
`EvertseInterface`: the statement of `CandidateI.GridConvex.grid_convex_marked`. -/
theorem _root_.CandidateTrust.GridInputs.grid_convex_marked_of_evertse
    (ev : CandidateTrust.EvertseInterface) :
    type_of% @CandidateI.GridConvex.grid_convex_marked := by
  intro S L C U D A B hs u num red sat sub α e mark
  have w := vectorData hs u num red
  exact conclusion_of_spec sat sub w embed mark.1.2 fun W =>
    complex_form (CandidateTrust.Evertse.I4Base.markedAtPoint ev α e mark S W _ (w.sol W))

end
end CandidateI.GridConvex

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let size ← checkUnion #[``CandidateTrust.GridInputs.grid_convex_iota_of_baker,
      ``CandidateTrust.GridInputs.grid_convex_marked_of_evertse]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"GRIDINPUTS closures free of the provider and of Matveev (union {size}); standard axioms"

/-! Report (as in `trust.LD3Check`). Fails unless only the standard axioms are used. -/
open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let names : Array Name := #[``CandidateI.GridConvex.grid_convex_iota,
    ``CandidateI.GridConvex.grid_convex_marked,
    ``CandidateTrust.GridInputs.grid_convex_iota_of_baker,
    ``CandidateTrust.GridInputs.grid_convex_marked_of_evertse]
  let provNames : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic]
  let provMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let matNames : List Name := [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let matMods : List Name := [`Matveev]
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let cl := unionClosure env #[n]
    let inMods (ms : List Name) : Bool := cl.toList.any fun c =>
      match moduleOf? env c with
      | some m => ms.any (·.isPrefixOf m)
      | none => false
    let prov := provNames.any cl.contains || inMods provMods
    let mat := matNames.any cl.contains || inMods matMods
    let axs ← collectAxioms n
    let nonstd := axs.toList.filter fun a => !std.contains a
    unless nonstd.isEmpty do throwError "LD3CHECK {n} uses the non-standard {nonstd}"
    logInfo m!"LD3CHECK {n} closure={cl.size} provider={prov} matveev={mat}"
