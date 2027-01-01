import trust.CutLib
import CandidateI.FacePrinted
import CandidateI.PairconesPrinted
import CandidateI.ShiftsPrinted
import CandidateI.NamedCompositions
import CandidateI.TransferPrinted
import CandidateI.PascalMultinomial
import CandidateI.PascalTriple
import CandidateI.PascalAbstract
import CandidateI.SmoothSeries
import CandidateI.FamMin
import trust.LogLink
import trust.ThirdVarying

/-!
# Dependency report of the round-388 LD3 candidate theorems

For each theorem the `run_meta` block reports whether its closure
(`CandidateTrust.CutLib.unionClosure`) reaches the subspace provider (names
`w546447.w765667`, `Check103.*`, `I4Descenso.arithmetic`; modules `P.*`, `Q.*`,
`Statements.EffectiveSubspaceProved`) and the Matveev library (names `Matveev.matveev_real`,
`Matveev.matveev`, `Port103.provider`, `Port103.realQ`; modules `Matveev.*`), and fails unless
every theorem uses only the standard axioms. It reports; it does not require a closure to be
free of either input. No declaration is added.
-/

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let names := #[``CandidateI.PascalAbstract.pascal_abstract_G,
    ``CandidateI.SmoothSeries.smooth_two_thirds, ``CandidateI.FamMin.famChoice_printed_min,
    ``CandidateTrust.LogLink.noRelation_of_printedInputB,
    ``CandidateTrust.LogLink.third_of_printedInputB,
    ``CandidateTrust.ThirdVarying.thirdAtEmbedding_varying,
    ``CandidateTrust.ThirdVarying.varying_of_printedInputB,
    ``CandidateI.ShiftsPrinted.shifts_of_pack,
    ``CandidateI.FacePrinted.face_printed, ``CandidateI.FacePrinted.faceLocal_printed,
    ``CandidateI.FacePrinted.classRank_symbols, ``CandidateI.PairconesPrinted.paircones_printed,
    ``CandidateI.PairconesPrinted.strictLocal_printed, ``CandidateI.ShiftsPrinted.shifts_printed,
    ``CandidateI.ShiftsPrinted.paircones_full,
    ``CandidateI.NamedCompositions.firstpowers_iota_closed,
    ``CandidateI.NamedCompositions.liftdegree_printed,
    ``CandidateI.NamedCompositions.homlift_printed,
    ``CandidateI.NamedCompositions.pascalTwoThirds,
    ``CandidateI.PascalMultinomial.pascal_two_thirds_series,
    ``CandidateI.PascalMultinomial.pascal_two_thirds_printed,
    ``CandidateI.PascalTriple.pascal_two_thirds_triples,
    ``CandidateI.PascalTriple.triples_transcendental,
    ``CandidateI.TransferPrinted.transfer_printed,
    ``CandidateI.TransferPrinted.transfer_printed_prefix]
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
