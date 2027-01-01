import ArticleI
import StableI
import trust.CutLib
import trust.Interfaces

/-!
# Cut project: the rational subspace theorem as an explicit hypothesis

Generated dependency check.

Some stable theorems take `RationalPadicSubspaceTheorem` as a hypothesis instead of using the
provider (Theorem 7.3 and the ray lemmas of §7, `primitiveBandFinitenessOfSubspace`). Here the
hypothesis is weakened to `CandidateTrust.EvertseInterface` wherever the proof uses it only through
`primitiveBandFinitenessOfSubspace` (phase 3 of `trust.CutSubspace`). Results
`CandidateTrust.EvertseP.* : EvertseInterface → <type with the subspace hypothesis removed>` are
CONDITIONAL on `EvertseInterface`.
-/

open Lean Meta Elab Command CandidateTrust.CutLib

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 100000

namespace CandidateTrust.CutPremises

/-- Theorems with a `RationalPadicSubspaceTheorem` hypothesis (from binders-I.tsv). -/
def roots : Array Name := #[
  `ArticleI.Manuscript.primitiveBandFinitenessOfSubspace,
  `I4Contacto.Angles.faceAngleSupply,
  `I4Contacto.Angles.faceAngleSupplyWithAbscissae,
  `I4Contacto.Angles.nonsingular,
  `I4Contacto.Angles.r4RayMultipliers,
  `I4Contacto.Angles.rayRegular]

/-- Constants of their closure whose type mentions the subspace theorem, dependency first. -/
def order : Array Name := #[
  `ArticleI.Manuscript.descentBadTuplesCover,
  (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "_private") "EvertseRationalDescent") 0) "ArticleI") "Manuscript") "partialEstimateFinOfSubspace"),
  `ArticleI.Manuscript.rationalPartialSumBoundOfSubspace,
  `ArticleI.Manuscript.primitiveBandFinitenessOfSubspace,
  `I4Contacto.Angles.nonsingular,
  `I4Contacto.Angles.rayRegular,
  `I4Contacto.Angles.rayQuotientRegular,
  `I4Contacto.Angles.rayQuotientCommon,
  `I4Contacto.Angles.r4RayMultipliers,
  `I4Contacto.Angles.faceAngleSupplyWithAbscissae,
  `I4Contacto.Angles.faceAngleSupply]

def evertse : Pattern :=
  { head := ``ArticleI.Manuscript.primitiveBandFinitenessOfSubspace, arity := 1,
    fn := fun x y args => if hasFV x args[0]! then some y else none }

end CandidateTrust.CutPremises

open CandidateTrust CandidateTrust.CutPremises in
run_meta do
  let t0 ← IO.monoMsNow
  let (done, fail) ← weakenAll [``ArticleI.Manuscript.RationalPadicSubspaceTheorem]
    (.const ``CandidateTrust.EvertseInterface []) [evertse] `CandidateTrust.CutP order
  logInfo m!"CUT premises weakened={done.size} failed={fail.size} ms={(← IO.monoMsNow) - t0}"
  for (n, msg) in fail do logInfo m!"CUT premises-fail {n}: {msg}"
  let mut names : Array Name := #[]
  for r in roots do
    match done.find? r with
    | some (_, n) =>
      let info ← getConstInfo n
      let name := `CandidateTrust.EvertseP ++ r
      addDecl (.thmDecl
        { name := name, levelParams := info.levelParams, type := info.type,
           value := .const n (info.levelParams.map Level.param) })
      names := names.push name
      logInfo m!"CUTRESULT {r} level=evertse-premise theorem={name}"
    | none => logInfo m!"CUTRESULT {r} level=subspace-premise"
  let size ← checkUnion names [``w546447.w765667, ``I4Descenso.arithmetic, ``Check103.rational,
    ``Check103.published] [`P, `Q, `Statements.EffectiveSubspaceProved]
  logInfo m!"CUT checked theorems={names.size} unionClosure={size}"
