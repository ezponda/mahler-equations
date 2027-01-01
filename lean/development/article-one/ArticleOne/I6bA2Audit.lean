import ArticleOne.I6bA2Examples
import ArticleOne.I6bA2Opening
import Lean.Util.FoldConsts

open Lean Elab Command

private def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (fun i => env.allImportedModuleNames[i.toNat]!)).getD .anonymous

private def foundation (m : Name) : Bool :=
  [`Mathlib,`Lean,`Init,`Std,`Batteries,`Aesop,`Qq,`Plausible,`ProofWidgets].contains m.getRoot

/-- Types and bodies, including bodies of opaque theorems. For the
published endpoints we also walk the foundation declarations. -/
private def reachable (env : Environment) (root : Name) (full : Bool) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while let some n := pending.back? do
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      unless (!full && (foundation (moduleOf env n) || n == ``w546447.w765667)) do
        let some info := env.find? n | throwError "Missing declaration: {n}"
        for dep in info.getUsedConstantsAsSet do
          unless seen.contains dep do pending := pending.push dep
  return seen

private def forbidden (env : Environment) (n : Name) : Bool :=
  let m := moduleOf env n
  if foundation m then false else
  let module := m.toString.toLower
  let name := n.toString.toLower
  [`I4Base.PrintedFace.functionalDegree,`I4Base.PrintedFace.functionEval_injective,
    `ArticleI.privateWeights,`ArticleI.privateDivision,`ArticleI.rotatedDescent,
    `ArticleI.orderStep,`ArticleI.seriesDescent,`ArticleI.mixedContact,`sorryAx].contains n ||
    ["i4contactofixedorder","i4contactogrlex","i4contactorotatedgrlex",
      "i4contactoorder","i4contactoactual","i4contactoanglefacelocal"].any (fun p => p.isPrefixOf module) ||
    ["fixedorder","orderofcontact","ordercontact","contactpair","matveev"].any
      (fun p => (name.splitOn p).length > 1 || (module.splitOn p).length > 1)

set_option maxHeartbeats 23000000 in
run_cmd do
  let env ← getEnv
  let required := [``I6bA2.atPowerCondition,``I4Base.PrintedMark.specializes,
    ``I4Descenso.PrintedRotation.markedRankAndIdeal,``I4Descenso.commonMarkedPlace,
    ``I4Descenso.IndependentRoutes.functionalDegree,``I4Descenso.Functional.noPolynomialRelation,
    ``I4Descenso.Functional.reciprocalInfinite,``I4Descenso.rationalBandIndependence,
    ``I4Descenso.fromSubspace,``I4Descenso.arithmetic,``w546447.w765667]
  let roots := [``I6bA2.second,``I6bA2.atPisotRoot,``I6bA2.atSalemRoot,
    ``I6bA2.atPisotReciprocal,``I6bA2.atSalemReciprocal,
    ``I6bA2.atIntegerReciprocal,``I6bA2.atSqrtTwoReciprocal]
  for root in roots do
    let used ← reachable env root (root == ``I6bA2.second)
    let missing := required.filter (fun n => !used.contains n)
    let banned := used.toList.filter (forbidden env)
    unless missing.isEmpty && banned.isEmpty do
      throwError "{root}: missing {missing}, unexpected {banned}"
    logInfo m!"{root}: {used.toList.length} declarations; marked and functional descent, Subspace Theorem, no contact estimate or Matveev."
  let whole ← reachable env ``I6bA2.opening true
  let expected := [``I4R4Final.first,``I6bA2.second,``I4R4Final.third,
    ``I4ExternalInputs.MatveevRealQ,``I4ExternalInputs.matveevQ_of_realQ,``w546447.w765667]
  unless expected.all whole.contains && !whole.contains ``I4R4Final.second do
    throwError "Unexpected opening route; missing {expected.filter (fun n => !whole.contains n)}"
  let third ← reachable env ``I4R4Final.third false
  let first ← reachable env ``I4R4Final.first false
  unless third.contains ``I4ExternalInputs.MatveevRealQ &&
      !first.contains ``I4ExternalInputs.MatveevRealQ do
    throwError "Wrong branch for Matveev"
  logInfo m!"Opening: {whole.toList.length} declarations; R4 first and third, R6b second. Matveev is used by third."
