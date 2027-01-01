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
# Dependency report of every declaration named by COV's judgments (main and staged), Article II (generated)

Generated dependency check.
For each declaration, the `run_meta` block logs the number of constants of its closure in the OpenAI
library (`OAI.*`), the subspace provider, the Matveev library and Article I's side, and its axioms
(the format of `trust.DepsII`), or that it is absent from this environment. A nonzero provider,
Matveev or Article I count is an error. No declaration is added.
-/

namespace CandidateTrust.DepsStagedII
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
end CandidateTrust.DepsStagedII

open Lean Meta Elab Command CandidateTrust.CutLib CandidateTrust.DepsStagedII in
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let names : Array Name := #[
    `II175.h1,
    `II175.h2,
    `II175.h3,
    `CandidateII.Mixed.mixed_weights_complex,
    `CandidateII.Mixed.mixed_weights_finite,
    `CandidateII.Mixed.Theorem56,
    `CandidateII.Mixed.constants_complex,
    `CandidateII.Mixed.constants_finite,
    `CandidateII.Mixed.constants_padic,
    `CandidateII.Mixed.transport_complex,
    `CandidateII.Mixed.transport_finite,
    `CandidateII.Bridge.abstract_holomorphic,
    `CandidateII.Bridge.abstract_exists,
    `II204.main204,
    `CandidateII.Bridge.main_ordinary,
    `CandidateII.Bridge.cor11_euler,
    `CandidateII.Bridge.cor11_ordinary,
    `CandidateII.Bridge.cor11_holomorphic,
    `II177.cor11204,
    `CandidateII.Bridge.cor12_euler,
    `CandidateII.Bridge.cor12_ordinary,
    `CandidateII.Bridge.cor12_holomorphic,
    `II177.cor12204,
    `CandidateII.Bridge.cor12_values,
    `II177.evaluated204,
    `CandidateII.Bridge.derivatives_iff,
    `CandidateII.Bridge.derivatives_iff_with,
    `CandidateII.Bridge.euler_value,
    `CandidateII.Bridge.hypertranscendental,
    `CandidateII.Bridge.no_differential_equation,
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
    `CandidateII.Bridge.localAt_of_tests,
    `CandidateII.Bridge.tests_swapAt]
  let sideI : List Name := [`ArticleOne, `ArticleI, `StableI, `CandidateI, `Port103, `Check103]
  let prov : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let g := depGraph env names
  let flags := libFlags env
  let bad := reachAxiom env g
  for n in names do
    unless env.contains n do
      logInfo m!"DEPSII {n} absent"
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
