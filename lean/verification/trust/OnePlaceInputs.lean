import trust.CutSubspace
import CandidateI.OnePlaceFinite
import CandidateI.PlaceCompositions
import CandidateI.ValuePlaceMain
import CandidateI.DescentMeasure

/-!
# Corollary 17.3 (Theorem 2.1(c) at a contracting place of any kind), Corollary 2.3 under (PS) and
# the widened descent statements, on input (a)

Roots: `CandidateI.OnePlace.onePlace_printed` (LM2, Corollary 17.3 with Theorem 2.1(c)),
`CandidateI.PlaceCompositions.scalar_marked` (Corollary 2.3, values, under (PS)), and
`CandidateI.BridgeDescent.{bandIndependence_any, shortMeasure_any, shortMeasure_printed,
scalarcells_any, scalarcells_markOne_any}`. They reach the subspace provider only through stable constants that
`trust.CutSubspace` converted (for example `I4Descenso.onestep`,
`I4Base.PrimitiveSeeds.scalarValue`).

The `run_meta` block converts the constants of the modules `CandidateI.OnePlaceFinite`,
`CandidateI.PlaceCompositions`, `CandidateI.BridgeDescent` and `CandidateI.DescentMeasure` in the closure of the roots, in
post-order of their dependencies (a depth-first visit restricted to these modules). A constant `u`
that uses a stable constant `d` converted by `trust.CutSubspace` (its phase-3 version
`CandidateTrust.Cut3.CandidateTrust.Cut2.CandidateTrust.Cut1.d`, of type
`∀ h : EvertseInterface, <type of d>`), or an already converted constant, gets the version
`CandidateTrust.OnePlaceInputs.V.u : ∀ h : EvertseInterface, <type of u>`, in which every such `d`
is replaced by its version applied to `h`. Every added declaration is checked by the kernel. A
constant that uses a converted stable constant without a phase-3 version is not converted (a log
line names it). The conversion stops after 60 s (a log line says where).

For each converted root, `CandidateTrust.OnePlaceInputs.<root>_of_evertse` is CONDITIONAL on
`EvertseInterface`. `checkUnion` fails unless the union of their closures contains no constant of
the subspace provider and none of the Matveev library, and each uses only the standard axioms.
The report block gives the flags of the versions and of `CandidateI.ValuePlace.corollary_15_4`
(Corollary 15.4), with their axioms. (The roots themselves reach the provider; their flags are in
`trust.DepsStagedI` after the freeze.)
-/

open Lean Meta Elab Command CandidateTrust.CutLib

run_meta do
  let env ← getEnv
  let roots : Array Name := #[``CandidateI.OnePlace.onePlace_printed,
    ``CandidateI.PlaceCompositions.scalar_marked,
    ``CandidateI.BridgeDescent.bandIndependence_any, ``CandidateI.BridgeDescent.shortMeasure_any,
    ``CandidateI.BridgeDescent.shortMeasure_printed,
    ``CandidateI.BridgeDescent.scalarcells_any, ``CandidateI.BridgeDescent.scalarcells_markOne_any]
  let mods : List Name := [`CandidateI.OnePlaceFinite, `CandidateI.PlaceCompositions,
    `CandidateI.BridgeDescent, `CandidateI.DescentMeasure]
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
  let pre := `CandidateTrust.OnePlaceInputs.V
  let mut newName : NameMap Name := {}
  let mut failed : NameSet := {}
  for u in order do
    if (← IO.monoMsNow) - t0 > 60000 then
      logInfo m!"ONEPLACE time budget reached before {u}"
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
        logInfo m!"ONEPLACE blocked: {u} uses {first.toList.map fun d => s!"{d} ({moduleOf? env d})"}"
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
      logInfo m!"ONEPLACE kernel failure at {u}: {ex.toMessageData}"
      failed := failed.insert u
  logInfo m!"ONEPLACE converted {newName.size} new constants of {order.size}"
  let mut names : Array Name := #[]
  for r in roots do
    let info ← getConstInfo r
    match newName.find? r with
    | none => logInfo m!"ONEPLACE {r}: no version (not reached or not converted)"
    | some src =>
      let lv := info.levelParams.map Level.param
      let name := Name.mkStr `CandidateTrust.OnePlaceInputs (r.getString! ++ "_of_evertse")
      let ty := Expr.forallE `h ev info.type .default
      try
        addDecl (.thmDecl
          { name := name, levelParams := info.levelParams, type := ty, value := .const src lv })
        names := names.push name
        logInfo m!"ONEPLACE {r} version {name}"
      catch ex => logInfo m!"ONEPLACE {r}: statement differs: {ex.toMessageData}"
  let size ← checkUnion names
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `ArticleI.Manuscript.reciprocalWithReleasedProvider,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"ONEPLACEINPUTS closures free of the provider and of Matveev ({names.size} versions, union {size}); standard axioms"

/-! Report (as in `trust.LD3Check`). Fails unless only the standard axioms are used. -/
open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let base : Array Name := #[``CandidateI.OnePlace.onePlace_printed,
    ``CandidateI.PlaceCompositions.scalar_marked,
    ``CandidateI.BridgeDescent.bandIndependence_any, ``CandidateI.BridgeDescent.shortMeasure_any,
    ``CandidateI.BridgeDescent.shortMeasure_printed,
    ``CandidateI.BridgeDescent.scalarcells_any, ``CandidateI.BridgeDescent.scalarcells_markOne_any]
  let names := base.map (fun r => Name.mkStr `CandidateTrust.OnePlaceInputs
    (r.getString! ++ "_of_evertse")) ++ #[``CandidateI.ValuePlace.corollary_15_4]
  let provNames : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic]
  let provMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let matNames : List Name := [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let matMods : List Name := [`Matveev]
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    unless env.contains n do
      logInfo m!"LD3CHECK {n} absent"
      continue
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
