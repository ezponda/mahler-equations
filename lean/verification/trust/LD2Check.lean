import trust.CutLib
import CandidateI.PascalAbstract
import CandidateI.SmoothSeries
import CandidateI.FamMin
import CandidateI.PairconesPrinted

/-!
# Closure check of the round-388 LD2 candidate theorems

For the main theorems of `CandidateI.PascalAbstract`, `CandidateI.SmoothSeries` and
`CandidateI.FamMin`,
`CandidateI.FacePrinted` and `CandidateI.PairconesPrinted`, the `run_meta` block checks (`CandidateTrust.CutLib.checkUnion`) that the union
of their closures contains no constant of the subspace provider (modules `P.*`, `Q.*`,
`Statements.EffectiveSubspaceProved`; names `w546447.w765667`, `Check103.*`,
`I4Descenso.arithmetic`) and none of the Matveev library (modules `Matveev.*`; `Port103.realQ`,
`Port103.provider`), and that each theorem uses only the standard axioms. No declaration is added.
`CandidateI.PairconesPrinted.paircones_printed` is checked against the Matveev library only: like
the stable `I4Contacto.Run102.pairconesComplex` it reaches the subspace provider
(`w546447.w765667`, `I4Descenso.arithmetic`; Lemma 3.3 of Article I).
-/

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let names := #[``CandidateI.PascalAbstract.pascal_abstract,
    ``CandidateI.PascalAbstract.pascal_abstract_G, ``CandidateI.SmoothSeries.smooth_transcendental,
    ``CandidateI.SmoothSeries.smooth_two_thirds, ``CandidateI.FamMin.famChoice_printed_min,
    ``CandidateI.FacePrinted.face_printed, ``CandidateI.FacePrinted.faceLocal_printed]
  let s1 ← checkUnion names [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic] [`P, `Q, `Statements.EffectiveSubspaceProved]
  let s2 ← checkUnion (names.push ``CandidateI.PairconesPrinted.paircones_printed)
    [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ] [`Matveev]
  logInfo m!"LD2CHECK closures free of the provider ({s1}) and of Matveev ({s2}, with paircones_printed); standard axioms"
