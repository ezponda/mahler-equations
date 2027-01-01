import MixedChain
import MixedRows
import MixedPoles
import Lambert
import MixedIdeal
import JetRank
import SmithLinear
import CandidateII.Mixed.Dirichlet
import CandidateII.Mixed.Tower
import CandidateII.Mixed.Rows
import CandidateII.Mixed.Values
import CandidateII.Mixed.Independence
import CandidateII.Mixed.Transport
import CandidateII.Mixed.Blocks
import CandidateII.Mixed.Statement
import CandidateII.Mixed.Gluing
import CandidateII.Mixed.Lemma512
import CandidateII.Mixed.AllPlaces
import CandidateII.Mixed.Integrality
import CandidateII.Mixed.ConstField
import CandidateII.Mixed.RatPoles
import CandidateII.Mixed.WireReduce
import CandidateII.Mixed.WireValue
import CandidateII.Mixed.ConstZero
import CandidateII.Mixed.ConstZeroGeneric
import CandidateII.Mixed.JointZero
import CandidateII.Mixed.ScalarInduction
import CandidateII.Mixed.WittTop
import CandidateII.Mixed.ConstWitt
import CandidateII.Mixed.ConstGeneric
import CandidateII.Mixed.ConstLevels
import CandidateII.Mixed.ConstActual
import CandidateII.Mixed.JointTools
import CandidateII.Mixed.JointLayer
import CandidateII.Mixed.JointTotal
import CandidateII.Mixed.JointLevels
import CandidateII.Mixed.JointFull
import CandidateII.Mixed.JointActual
import CandidateII.Mixed.JointSpread
import CandidateII.Mixed.Specialization
import CandidateII.Mixed.Chart
import CandidateII.Mixed.ColChart
import CandidateII.Mixed.ConstCols
import CandidateII.Mixed.ConstInt
import CandidateII.Mixed.ConstChart
import CandidateII.Mixed.VarChart
import CandidateII.Mixed.JointContact
import CandidateII.Mixed.TowerSum
import CandidateII.Mixed.ConstTower
import CandidateII.Mixed.ConstControl
import CandidateII.Mixed.JointTower
import CandidateII.Mixed.Main56
import CandidateII.Mixed.Constants56
import CandidateII.Bridge.Derivatives
import CandidateII.Bridge.Functions
import CandidateII.Bridge.Corollaries
import CandidateII.Bridge.DivisorDescent
import CandidateII.Bridge.LocNonzero
import CandidateII.Bridge.FixedParameter
import CandidateII.Bridge.Hyper
import CandidateII.Bridge.Twin
import CandidateII.Principal
import trust.CutLib

/-!
# Dependencies of the candidate Article II declarations (generated)

Generated dependency check.
For each declaration of a non-stable row of the II-R11-rc1 map, the `run_meta` block logs the number
of constants of its closure in the OpenAI library (`OAI.*`), the subspace provider (`P.*`, `Q.*`,
`Statements.EffectiveSubspaceProved`), the Matveev library and Article I's side, and its axioms.
A name absent from the environment is an error unless it is one of the four stable declarations that
the candidate modules do not import; so is a nonzero provider, Matveev or Article I count.
No declaration is added.
-/

namespace CandidateTrust.DepsII
open Lean
/-- The dependency graph below `roots`: for each constant, the constants of its type and value.
Computed once; each closure below is a separate walk on it. -/
def depGraph (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut pending := roots
  let mut g : Std.HashMap Name (Array Name) := {}
  while h : pending.size > 0 do
    let next := pending[pending.size - 1]
    pending := pending.pop
    unless g.contains next do
      let ds : Array Name := match env.find? next with
        | some info => info.getUsedConstantsAsSet.toArray
        | none => #[]
      g := g.insert next ds
      for d in ds do
        unless g.contains d do pending := pending.push d
  return g
/-- The constants on which `n` depends, `n` included, without those of the libraries (which cannot
depend on this project): the same count as `CutLib.unionClosure`. -/
def closureG (env : Environment) (flags : Array Bool) (g : Std.HashMap Name (Array Name))
    (n : Name) : Std.HashSet Name := Id.run do
  let mut pending := #[n]
  let mut visited : Std.HashSet Name := {}
  while h : pending.size > 0 do
    let next := pending[pending.size - 1]
    pending := pending.pop
    unless visited.contains next || CutLib.inLib flags env next do
      visited := visited.insert next
      for d in g.getD next #[] do
        unless visited.contains d do pending := pending.push d
  return visited
/-- The constants whose closure, libraries included, contains an unproved constant other
than the three standard ones. Walks the graph backwards until nothing is added. -/
def reachAxiom (env : Environment) (g : Std.HashMap Name (Array Name)) : Std.HashSet Name :=
    Id.run do
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut r : Std.HashSet Name := {}
  for (c, _) in g.toList do
    if let some (.axiomInfo _) := env.find? c then
      unless std.contains c do r := r.insert c
  let mut changed := !r.isEmpty
  while changed do
    changed := false
    for (c, ds) in g.toList do
      unless r.contains c do
        if ds.any fun d => r.contains d then
          r := r.insert c
          changed := true
  return r
end CandidateTrust.DepsII

open Lean Meta Elab Command CandidateTrust.CutLib CandidateTrust.DepsII in
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let names : Array Name := #[
    `CandidateII.Bridge.twin_example,
    `CandidateII.Bridge.twin_value,
    `CandidateII.Bridge.mixed_family,
    `CandidateII.Bridge.mixed_family_universal,
    `CandidateII.Bridge.worked_adjoin,
    `CandidateII.Bridge.worked_adjoin_numbers,
    `CandidateII.Bridge.worked_holomorphic,
    `CandidateII.Bridge.nonzero_i,
    `CandidateII.Bridge.nonzero_ii,
    `CandidateII.Bridge.nonzero_last,
    `CandidateII.Bridge.log_solution,
    `CandidateII.Bridge.tests_iff,
    `CandidateII.Bridge.d_ne_zero_of_pair,
    `CandidateII.Bridge.d_ne_zero_of_longer,
    `CandidateII.Bridge.r1_iff_distinct,
    `CandidateII.Bridge.r1_of_single,
    `CandidateII.Bridge.comparison_same_index,
    `II194.excluded,
    `CandidateII.Mixed.ConstEq,
    `CandidateII.Mixed.ConstEq.symbol,
    `CandidateII.Mixed.sol_eq,
    `CandidateII.Mixed.eq_sol,
    `CandidateII.Mixed.W,
    `CandidateII.Mixed.toSeries_sol,
    `CandidateII.Mixed.op_injective,
    `CandidateII.Mixed.toSeries_op_mul,
    `CandidateII.Mixed.polyBounded_W,
    `CandidateII.Mixed.PolyBounded.summable,
    `CandidateII.Mixed.integral_W_const,
    `CandidateII.Mixed.mixed_weights_complex,
    `CandidateII.Mixed.mixed_weights_finite,
    `CandidateII.Mixed.Theorem56,
    `CandidateII.Mixed.constants_complex,
    `CandidateII.Mixed.constants_finite,
    `CandidateII.Mixed.constants_padic,
    `CandidateII.Mixed.transport_complex,
    `CandidateII.Mixed.transport_finite,
    `II221.strictFromWords,
    `II221.remark56,
    `CandidateII.Mixed.Label,
    `CandidateII.Mixed.U,
    `CandidateII.Mixed.U_chain,
    `CandidateII.Mixed.tower_closed,
    `CandidateII.Mixed.integral_divided_differences,
    `CandidateII.Mixed.integral_sol,
    `CandidateII.Mixed.back,
    `CandidateII.Mixed.ev_W_expand,
    `CandidateII.Mixed.letters_newton,
    `CandidateII.Mixed.label_mul,
    `CandidateII.Mixed.wImage,
    `CandidateII.Mixed.wImage_independent,
    `CandidateII.Mixed.newton_diag_ne_zero,
    `CandidateII.Mixed.terminal_column,
    `CandidateII.Mixed.independent_W,
    `CandidateII.Mixed.algebraicIndependent_of_rows,
    `CandidateII.Mixed.const_reduction,
    `CandidateII.Mixed.relation_of_dependence,
    `CandidateII.Mixed.graded_generic,
    `CandidateII.Mixed.joint_scalar_frame,
    `CandidateII.Mixed.const_actual_generic,
    `CandidateII.Mixed.const_witt_generic,
    `CandidateII.Mixed.constTuple_eq,
    `CandidateII.Mixed.Ser_chain,
    `CandidateII.Mixed.const_zero_generic,
    `CandidateII.Mixed.joint_actual_generic,
    `CandidateII.Mixed.joint_actual_scalar,
    `CandidateII.Mixed.joint_zero_generic,
    `CandidateII.Mixed.joint_generic_of_scalar,
    `CandidateII.Mixed.gluing_exclusion,
    `CandidateII.Mixed.joint_genericity_of_tests,
    `BetaII.SmithLinear.finrank_shift_changes,
    `BetaII.SmithLinear.finrank_shift,
    `BetaII.JetRank.rank_formula,
    `BetaII.JetRank.rank_jump,
    `II178.collision204]
  let sideI : List Name := [`ArticleOne, `ArticleI, `StableI, `CandidateI, `Port103, `Check103]
  let prov : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let g := depGraph env names
  let flags := libFlags env
  let bad := reachAxiom env g
  for n in names do
    unless env.contains n do
      if [`II194.excluded, `II221.strictFromWords, `II221.remark56, `II178.collision204].contains n then
        logInfo m!"DEPSII {n} absent"
      else logError m!"DEPSII {n} absent"
      continue
    let cl := closureG env flags g n
    let mut oai : Nat := 0
    let mut pr : Nat := 0
    let mut mv : Nat := 0
    let mut si : Nat := 0
    for c in cl do
      if let some m := moduleOf? env c then
        if (`OAI).isPrefixOf m then oai := oai + 1
        if prov.any (·.isPrefixOf m) then pr := pr + 1
        if (`Matveev).isPrefixOf m then mv := mv + 1
        if sideI.any (·.isPrefixOf m) then si := si + 1
    if bad.contains n then throwError "DEPSII {n} uses a non-standard assumption"
    logInfo m!"DEPSII {n} oai={oai} provider={pr} matveev={mv} sideI={si} axioms=[standard]"
    if pr + mv + si > 0 then logError m!"DEPSII {n} reaches a forbidden library"
