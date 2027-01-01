import trust.CutSubspace
import CandidateI.Orbits.SingleOrbit
import CandidateI.Orbits.MarkedBound

/-!
# Corollary 17.3, second assertion, and Corollary 13.3 on input (a)

Roots: `CandidateI.Orbits.SingleOrbit.{singleorbit_transfer, threeHalves}` (Corollary 17.3, second assertion) and
`CandidateI.Orbits.MarkedBound.{bound_of_values, markedbound}` (Corollary 13.3). They reach the subspace provider
only through stable constants that `trust.CutSubspace` converted. The conversion is the one of
`trust.OnePlaceInputs`, applied to the constants of the modules listed in `mods`.

For each converted root, `CandidateTrust.OrbitInputs.<root>_of_evertse` is CONDITIONAL on `EvertseInterface`
(input (a)). The block fails unless the union of the closures of the versions contains no constant of the subspace
provider and none of the Matveev library, and each uses only the standard axioms.
-/

open Lean Meta Elab Command CandidateTrust.CutLib

run_meta do
  let env ← getEnv
  let roots : Array Name := #[``CandidateI.Orbits.SingleOrbit.singleorbit_transfer,
    ``CandidateI.Orbits.SingleOrbit.threeHalves, ``CandidateI.Orbits.MarkedBound.bound_of_values,
    ``CandidateI.Orbits.MarkedBound.markedbound]
  let mods : List Name := [`CandidateI.OnePlaceFinite, `CandidateI.Orbits.SingleOrbit,
    `CandidateI.Orbits.MarkedBound]
  let inMods (c : Name) : Bool := match moduleOf? env c with
    | some m => mods.contains m
    | none => false
  -- post-order of the constants of these modules in the closure of the roots (a depth-first
  -- visit that follows only constants of these modules)
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  for r in roots do
    if seen.contains r then continue
    let mut stack : Array (Name × Bool) := #[(r, false)]
    while !stack.isEmpty do
      let (c, expanded) := stack.back!
      stack := stack.pop
      if expanded then
        order := order.push c
        continue
      if seen.contains c then continue
      seen := seen.insert c
      stack := stack.push (c, true)
      if let some info := env.find? c then
        for d in info.getUsedConstantsAsSet do
          if inMods d && !seen.contains d then stack := stack.push (d, false)
  let t0 ← IO.monoMsNow
  let ev : Expr := .const ``CandidateTrust.EvertseInterface []
  let stable3 (d : Name) : Option Name :=
    let n3 := `CandidateTrust.Cut3 ++ (`CandidateTrust.Cut2 ++ (`CandidateTrust.Cut1 ++ d))
    if env.contains n3 then some n3 else none
  -- the phase-3 versions must take `EvertseInterface` first
  let pre := `CandidateTrust.OrbitInputs.V
  let mut newName : NameMap Name := {}
  let mut failed : NameSet := {}
  for u in order do
    if (← IO.monoMsNow) - t0 > 60000 then
      logInfo m!"ORBIT time budget reached before {u}"
      break
    let some info := env.find? u | continue
    let deps := info.getUsedConstantsAsSet
    let mut dirty := false
    let mut why : Array Name := #[]
    for d in deps do
      if newName.contains d then
        dirty := true
      else if failed.contains d then
        why := why.push d
      else if env.contains (`CandidateTrust.Cut1 ++ d) then
        dirty := true
        match stable3 d with
        | some n3 =>
          let ok := match (env.find? n3).map (·.type) with
            | some (.forallE _ (.const k []) _ _) => k == ``CandidateTrust.EvertseInterface
            | _ => false
          unless ok do why := why.push d
        | none => why := why.push d
    unless why.isEmpty do
      failed := failed.insert u
      let first := why.filter fun d => !failed.contains d
      unless first.isEmpty do
        logInfo m!"ORBIT blocked: {u} uses {first.toList.map fun d => s!"{d} ({moduleOf? env d})"}"
      continue
    unless dirty do continue
    let some v := info.value? (allowOpaque := true)
      | failed := failed.insert u
        continue
    let nm := newName
    let (ty, val) ← withLocalDeclD `h ev fun h => do
      let tr (e : Expr) : Expr := e.replace fun s => match s with
        | .const k ls =>
          match nm.find? k with
          | some k' => some (mkApp (.const k' ls) h)
          | none => (stable3 k).map fun k3 => mkApp (.const k3 ls) h
        | _ => none
      return (← mkForallFVars #[h] (tr info.type), ← mkLambdaFVars #[h] (tr v))
    try
      addVersion info (pre ++ u) ty val
      newName := newName.insert u (pre ++ u)
    catch ex =>
      logInfo m!"ORBIT kernel failure at {u}: {ex.toMessageData}"
      failed := failed.insert u
  logInfo m!"ORBIT converted {newName.size} new constants of {order.size}"
  let mut names : Array Name := #[]
  for r in roots do
    let info ← getConstInfo r
    match newName.find? r with
    | none => logInfo m!"ORBIT {r}: no version (not reached or not converted)"
    | some src =>
      let lv := info.levelParams.map Level.param
      let name := Name.mkStr `CandidateTrust.OrbitInputs (r.getString! ++ "_of_evertse")
      let ty := Expr.forallE `h ev info.type .default
      try
        addDecl (.thmDecl
          { name := name, levelParams := info.levelParams, type := ty, value := .const src lv })
        names := names.push name
        logInfo m!"ORBIT {r} version {name}"
      catch ex => logInfo m!"ORBIT {r}: statement differs: {ex.toMessageData}"
  let size ← checkUnion names
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `ArticleI.Manuscript.reciprocalWithReleasedProvider,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"ORBITINPUTS closures free of the provider and of Matveev ({names.size} versions, union {size}); standard axioms"

run_meta do
  let env ← getEnv
  for n in [`CandidateTrust.OrbitInputs.singleorbit_transfer_of_evertse,
      `CandidateTrust.OrbitInputs.threeHalves_of_evertse, `CandidateTrust.OrbitInputs.bound_of_values_of_evertse,
      `CandidateTrust.OrbitInputs.markedbound_of_evertse] do
    unless env.contains n do throwError "missing {n}"
