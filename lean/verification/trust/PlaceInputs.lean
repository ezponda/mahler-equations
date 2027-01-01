import trust.SparsePlaceInputs
import trust.CutLib
import CandidateI.PlaceCompositions

/-!
# Corollaries 2.3, 16.2 case iota and 16.4 case iota at every contracting place, on input (b)

Agent LM2's `CandidateI.PlaceCompositions.{firstpowers_iota, scalar_polynomial,
rectangle_iota_euler, rectangle_iota}` apply the theorems `...OfRealQ` to `Port103.realQ`. In
those proofs the hypothesis `mat : I4ExternalInputs.MatveevRealQ` enters only through
`CandidateI.SparsePlace.placeOfRealQ mat` (directly, or through `spec_iota`,
`rectangle_iota_eulerOfRealQ`).

The `run_meta` block below uses the cut transformations of `CandidateTrust.CutLib` (meta code; what
they add is checked by the kernel):

1. `abstractConst Port103.realQ`: the four closed theorems become
   `CandidateTrust.PlaceInputs.Abs.<name> : ∀ h : MatveevRealQ, <statement>`;
2. `weakenAll`: in `spec_iota`, the four `...OfRealQ` theorems and the four `Abs.<name>`, the binder
   `MatveevRealQ` becomes `CandidateTrust.BakerInterface`, every `placeOfRealQ mat` becomes
   `CandidateTrust.SparsePlaceInputs.place_logs (logsOfBaker baker)`, and every call of a weakened
   lemma a call of its weakened version (`CandidateTrust.PlaceInputs.Weak.*`); it fails if `mat`
   still occurs;
3. the theorems `CandidateTrust.PlaceInputs.<name>_of_baker :
   ∀ baker : BakerInterface, <statement of CandidateI.PlaceCompositions.<name>>`, CONDITIONAL on
   `BakerInterface`, whose value is the weakened `Abs.<name>`.

Then `checkUnion` fails unless the union of the closures of the four `..._of_baker` theorems
contains no constant of the subspace provider and none of the Matveev library, and each uses only
the standard axioms.
-/

open Lean Meta Elab Command CandidateTrust.CutLib

/-- `CandidateI.SparsePlace.placeOfRealQ` (arguments `S I _ f α mat`, then the rest) with
`mat` the old variable (or its eta-expansion `fun {n} => mat n`, as the elaborator writes it) becomes `CandidateTrust.SparsePlaceInputs.place_logs (logsOfBaker y)` (same
first five arguments, same rest). -/
def CandidateTrust.PlaceInputs.place : Pattern :=
  { head := ``CandidateI.SparsePlace.placeOfRealQ, arity := 6,
    fn := fun x y args =>
      if args[5]!.eta == x then
        some (mkAppN (.const ``CandidateTrust.SparsePlaceInputs.place_logs [])
          ((args.extract 0 5).push
            (mkApp (.const ``CandidateTrust.SparsePlaceInputs.logsOfBaker []) y)))
      else none }

open CandidateTrust CandidateTrust.PlaceInputs in
run_meta do
  let pc := `CandidateI.PlaceCompositions
  let closed : Array Name := #[pc ++ `firstpowers_iota, pc ++ `scalar_polynomial,
    pc ++ `rectangle_iota_euler, pc ++ `rectangle_iota]
  let abs := `CandidateTrust.PlaceInputs.Abs
  let d1 ← abstractConst ``Port103.realQ abs closed
  unless d1.size == closed.size do
    throwError "PLACEINPUTS abstraction: {d1.size} of {closed.size}"
  let order : Array Name := #[pc ++ `spec_iota, pc ++ `firstpowers_iotaOfRealQ,
    pc ++ `scalar_polynomialOfRealQ, pc ++ `rectangle_iota_eulerOfRealQ,
    pc ++ `rectangle_iotaOfRealQ] ++ closed.map (abs ++ ·)
  let (done, fail) ← weakenAll [``I4ExternalInputs.MatveevRealQ]
    (.const ``CandidateTrust.BakerInterface []) [place] `CandidateTrust.PlaceInputs.Weak order
  for (n, msg) in fail do logInfo m!"PLACEINPUTS weaken-fail {n}: {msg}"
  unless fail.isEmpty do throwError "PLACEINPUTS weakening failed"
  let mut names : Array Name := #[]
  for r in closed do
    let info ← getConstInfo r
    let some (_, src) := done.find? (abs ++ r) | throwError "PLACEINPUTS {r} not weakened"
    let name := Name.mkStr `CandidateTrust.PlaceInputs (r.getString! ++ "_of_baker")
    let ty := Expr.forallE `baker (.const ``CandidateTrust.BakerInterface []) info.type .default
    let lv := info.levelParams.map Level.param
    addDecl (.thmDecl
      { name := name, levelParams := info.levelParams, type := ty, value := .const src lv })
    names := names.push name
    logInfo m!"PLACEINPUTS {r} version {name}"
  let size ← checkUnion names
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"PLACEINPUTS closures free of the provider and of Matveev (union {size}); standard axioms"

/-! Report (as in `trust.LD3Check`): for each of LM2's four theorems and each version, whether its
closure reaches the subspace provider and the Matveev library. Fails unless only the standard
axioms are used. -/
open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let env ← getEnv
  let names := #[``CandidateI.PlaceCompositions.firstpowers_iota,
    ``CandidateI.PlaceCompositions.scalar_polynomial,
    ``CandidateI.PlaceCompositions.rectangle_iota_euler,
    ``CandidateI.PlaceCompositions.rectangle_iota,
    `CandidateTrust.PlaceInputs.firstpowers_iota_of_baker,
    `CandidateTrust.PlaceInputs.scalar_polynomial_of_baker,
    `CandidateTrust.PlaceInputs.rectangle_iota_euler_of_baker,
    `CandidateTrust.PlaceInputs.rectangle_iota_of_baker]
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
