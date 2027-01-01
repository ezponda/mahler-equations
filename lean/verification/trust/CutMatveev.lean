import ArticleI
import StableI
import trust.CutLib
import trust.Interfaces

/-!
# Cut project: the Matveev library

Generated dependency check.

`Port103.realQ` (Matveev's bound over Q, from the Matveev library) is replaced by a
hypothesis `CandidateTrust.MatveevInterface`, then weakened to
`CandidateTrust.BakerInterface`, for every theorem of the Article I environment whose
closure reaches `Port103.realQ`.

Every declaration added here is checked by the kernel when this file is compiled. The checks at
the end fail (an error) unless each conditional theorem
* has the type `∀ h : <interface>, <type of the original declaration>`,
* uses only the standard axioms, and
* has a constant closure that contains none of `Matveev.matveev_real`, `Matveev.matveev`, `Port103.provider`, `Port103.realQ` and no constant of a module of
  `Matveev.*`.
The theorems below are CONDITIONAL on the named interface; they are not counted as proved.
-/

open Lean Meta Elab Command CandidateTrust.CutLib

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 100000

namespace CandidateTrust.CutMatveev

/-- Every non-internal theorem of the Article I environment whose closure reaches `Port103.realQ`. -/
def roots : Array Name := #[
  `Port103.euler,
  `Port103.homogeneous,
  `Port103.lift,
  `Port103.measure,
  `Port103.opening,
  `Port103.ordinary,
  `Port103.scalar,
  `Port103.sparse,
  `Port103.third,
  `StableI.Closed.jointPure,
  `StableI.Closed.pascalCube,
  `StableI.Closed.pascalRectangle,
  `StableI.Closed.scalarSpecializes,
  `StableI.Closed.sparseGap,
  `StableI.Closed.sparseOrder,
  `StableI.Closed.sparsePascalAtTwoThirds,
  `StableI.Closed.thirdVarying,
  `Transport104.independentAt,
  `Transport104.thirdAtEmbedding]

/-- Dependency order 1 (computed from graph-I.tsv). -/
def order1 : Array Name := #[
  `Port103.euler,
  `Port103.homogeneous,
  `Port103.lift,
  `Port103.measure,
  `Port103.opening,
  `Port103.ordinary,
  `Port103.scalar,
  `Port103.sparse,
  `Port103.third,
  `StableI.Closed.jointPure,
  `StableI.Closed.pascalCube,
  `StableI.Closed.pascalRectangle,
  `StableI.Closed.scalarSpecializes,
  `StableI.Closed.sparseGap,
  `StableI.Closed.sparseOrder,
  `StableI.Closed.sparsePascalAtTwoThirds,
  `StableI.Closed.thirdVarying,
  `Transport104.independentAt,
  `Transport104.thirdAtEmbedding]

/-- Dependency order 2 (computed from graph-I.tsv). -/
def order2 : Array Name := #[
  `I4Dispersa.External.weaken,
  `I4Dispersa.External.fromMatveevQ,
  `I4Dispersa.logInput_fromMatveevQ,
  `I4ExternalInputs.matveevQ_of_realQ,
  `I4R4Final.third,
  `I4Base.Operators.Run102.eulerJetsOfRealQ,
  `I4ExternalInputs.realQ_of_statement,
  `Port103.realQ,
  `Port103.euler,
  `I4Base.articleOfMatveevQ,
  `I4ExternalInputs.openingOfRealQ,
  `I4Base.Run102.homliftOfRealQ,
  `Port103.homogeneous,
  `I4Base.Run102.liftdegreeOfRealQ,
  `Port103.lift,
  `I4Dispersa.measure_at_house_fromMatveevQ,
  `I4Dispersa.R4.measure,
  `Port103.measure,
  `I6bA2.openingBranchwise,
  `I6bA2.opening,
  `Port103.opening,
  `I4Base.Operators.Run102.ordinaryJetsOfRealQ,
  `Port103.ordinary,
  `I4Base.Run102.scalarValuePolynomial,
  `Port103.scalar,
  `I4Dispersa.Run102.monomialSeedOfRealQ,
  `Port103.sparse,
  `Port103.third,
  `I4Dispersa.R4.jointPure,
  `StableI.Closed.jointPure,
  `I4Base.theoremAOfMatveevQ,
  (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr Lean.Name.anonymous "_private") "ArticleOne") "I4DispersaR4Consumer") 0) "I4Dispersa") "R4") "a3"),
  `I4Dispersa.R4.pascalRectangle,
  `I4Dispersa.R4.pascalCube,
  `StableI.Closed.pascalCube,
  `StableI.Closed.pascalRectangle,
  `StableI.Closed.scalarSpecializes,
  `StableI.Closed.sparseGap,
  `StableI.Closed.sparseOrder,
  `I4Dispersa.R4.sparsePascalAtTwoThirds,
  `StableI.Closed.sparsePascalAtTwoThirds,
  `StableI.Closed.thirdVarying,
  `Transport104.independentAt,
  `Transport104.thirdAtEmbedding]

end CandidateTrust.CutMatveev

/-- Matveev's bound used through the qualitative Baker form `I4Dispersa.External.Logs`:
`@fromMatveevQ S mat hs` becomes `y S hs`. -/
def CandidateTrust.CutMatveev.baker : Pattern :=
  { head := ``I4Dispersa.External.fromMatveevQ, arity := 2,
    fn := fun x y args => if hasFV x args[1]! then some (mkApp y args[0]!) else none }

/-- The Matveev interface is the proposition `I4ExternalInputs.MatveevRealQ`. -/
theorem CandidateTrust.matveevInterface_eq :
    CandidateTrust.MatveevInterface = I4ExternalInputs.MatveevRealQ := rfl

/-- Matveev's bound gives the Baker interface (the formalization's own adapters). -/
theorem CandidateTrust.baker_of_matveev (h : CandidateTrust.MatveevInterface) :
    CandidateTrust.BakerInterface :=
  fun _ hs => I4Dispersa.External.fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ h) hs

open CandidateTrust CandidateTrust.CutMatveev in
run_meta do
  let t0 ← IO.monoMsNow
  let d1 ← abstractConst ``Port103.realQ `CandidateTrust.CutM1 order1
  logInfo m!"CUT phase1 abstracted={d1.size} ms={(← IO.monoMsNow) - t0}"
  let env1 ← getEnv
  let cur1 (u : Name) : Name :=
    if env1.contains (`CandidateTrust.CutM1 ++ u) then `CandidateTrust.CutM1 ++ u else u
  let (done3, fail3) ← weakenAll [``I4ExternalInputs.MatveevRealQ, ``I4Dispersa.External.MatveevQ]
    (.const ``CandidateTrust.BakerInterface []) [baker] `CandidateTrust.CutM3 (order2.map cur1)
  logInfo m!"CUT phase3 weakened={done3.size} failed={fail3.size} ms={(← IO.monoMsNow) - t0}"
  for (n, msg) in fail3 do logInfo m!"CUT phase3-fail {n}: {msg}"
  let bad := [``Matveev.matveev_real, ``Matveev.matveev, ``Port103.provider, ``Port103.realQ]
  let badMods := [`Matveev]
  let mut names : Array Name := #[]
  for r in roots do
    let info ← getConstInfo r
    let lv := info.levelParams.map Level.param
    let c1 := if d1.contains r then some (`CandidateTrust.CutM1 ++ r) else none
    let c3 := c1.bind fun n => (done3.find? n).map (·.2)
    let choice : Option (String × Name × Name) := match c3, c1 with
      | some n3, _ => some ("baker", ``CandidateTrust.BakerInterface, n3)
      | none, some n1 => some ("matveev", ``CandidateTrust.MatveevInterface, n1)
      | none, none => none
    let some (level, iface, src) := choice
      | logInfo m!"CUTRESULT {r} level=none"
    let name := (if level == "baker" then `CandidateTrust.Baker else `CandidateTrust.Matveev) ++ r
    let ty := Expr.forallE `h (.const iface []) info.type .default
    addDecl (.thmDecl
      { name := name, levelParams := info.levelParams, type := ty, value := .const src lv })
    names := names.push name
    logInfo m!"CUTRESULT {r} level={level} theorem={name}"
  let size ← checkUnion names bad badMods
  logInfo m!"CUT checked theorems={names.size} unionClosure={size} ms={(← IO.monoMsNow) - t0}"
