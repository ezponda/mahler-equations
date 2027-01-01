import Plane
import Denominator
import TwoBases
import Bridge
import Symbols
import FirstPowers
import PowerBasis
import CandidateI.Width
import CandidateI.Directions
import CandidateI.Forms
import CandidateI.Petridis
import CandidateI.Torsion
import CandidateI.Cramer
import CandidateI.Nested
import CandidateI.Algebraic
import CandidateI.TwoForms
import CandidateI.Powers
import CandidateI.ZeroSlope
import CandidateI.Inclusion
import CandidateI.Scales
import CandidateI.RotDiff
import CandidateI.Moved
import CandidateI.Enlarge
import CandidateI.Places
import CandidateI.Lifts
import CandidateI.PowersCases
import CandidateI.Increments
import CandidateI.Examples
import CandidateI.Orbits
import CandidateI.IncrementsAll
import CandidateI.RotDiffTwo
import CandidateI.MovedPoints
import CandidateI.FourExamples
import CandidateI.MovedPointsRoots
import CandidateI.MovedPointsComplex
import CandidateI.FourMonomial
import CandidateI.SmoothLambert
import CandidateI.LambertForm
import CandidateI.BridgeDescent
import CandidateI.BridgeFixed
import CandidateI.BridgeMark
import CandidateI.BridgeOrbit
import CandidateI.FacePrinted
import CandidateI.EquivCL
import CandidateI.NamedCompositions
import CandidateI.PascalAbstract
import CandidateI.PascalMultinomial
import CandidateI.PascalTriple
import CandidateI.PairconesPrinted
import CandidateI.ShiftsPrinted
import CandidateI.SmoothSeries
import CandidateI.ValuePlaceDefs
import CandidateI.ValuePlaceBound
import CandidateI.ValuePlaceIndepDefs
import CandidateI.ValuePlaceZeros
import CandidateI.ValuePlaceZerosChain
import CandidateI.ValuePlaceIndep
import CandidateI.ValuePlaceMain
import CandidateI.TransferPrinted
import CandidateI.DescentMeasure
import CandidateI.Thin.Moments
import CandidateI.Thin.Packets
import CandidateI.Thin.Phases
import CandidateI.Thin.PhaseScale
import CandidateI.Thin.Timing
import CandidateI.Thin.NoRelations
import CandidateI.Thin.PhasePack
import CandidateI.Thin.Families
import CandidateI.Thin.FamDiv
import CandidateI.Thin.ThinPhase
import CandidateI.Thin.Rank
import CandidateI.Thin.Invariance
import CandidateI.Thin.PacketClasses
import CandidateI.Thin.PhasesFam
import CandidateI.Thin.InvarianceP
import CandidateI.Thin.InvarianceS
import CandidateI.Thin.Observe
import CandidateI.Thin.Graded
import CandidateI.Thin.ThinComp
import CandidateI.Thin.CompClaim
import CandidateI.Thin.CompClasses
import CandidateI.Thin.CompTwist
import CandidateI.Thin.CompIndep
import CandidateI.Thin.CompLevels
import CandidateI.Thin.CompWords
import CandidateI.Thin.CompRows
import CandidateI.Thin.CompLin
import CandidateI.Thin.CompIii
import CandidateI.Thin.CompDim
import CandidateI.Thin.CompRank
import CandidateI.Thin.CompRankPk
import CandidateI.Thin.CompPkData
import CandidateI.Thin.CompExpand
import CandidateI.Thin.CompMonoWord
import CandidateI.Thin.CompSeries
import CandidateI.Thin.CompPrinted
import CandidateI.Thin.CompPrinted2
import CandidateI.Thin.ArithGap
import CandidateI.Thin.ArithTrunc
import CandidateI.Thin.ArithCount
import CandidateI.Thin.ArithFinal
import CandidateI.Thin.ArithLiouville
import CandidateI.Thin.ArithTransfer
import CandidateI.Thin.FinalStatement
import CandidateI.Thin.ConsBase
import CandidateI.Thin.ConsPowers
import CandidateI.Thin.ConsSteps
import CandidateI.Thin.ArithPacket
import CandidateI.Thin.ArithPacketPlace
import CandidateI.Thin.ArithSeries
import CandidateI.Thin.ArithEval
import CandidateI.Thin.ArithSeriesPlace
import CandidateI.Thin.ArithEvalPlace
import CandidateI.Thin.ArithCount2
import CandidateI.Thin.ArithPrinted
import CandidateI.Thin.ArithPrinted2
import CandidateI.Thin.ArithPrinted3
import CandidateI.Thin.CompOrder
import CandidateI.Thin.CompOrderT
import CandidateI.Thin.CompScale
import CandidateI.Thin.CompFinal
import CandidateI.Thin.CompTails
import CandidateI.Thin.CompFinal2
import CandidateI.Thin.FinalBasis
import CandidateI.Thin.FinalHeight
import CandidateI.Thin.FinalConst
import CandidateI.Thin.FinalScale
import CandidateI.Thin.FinalTransfer
import CandidateI.Thin.FinalShape
import CandidateI.Thin.FinalThin
import CandidateI.Thin.FinalClose
import CandidateI.Thin.ArithBox
import CandidateI.Thin.ArithBoxV
import CandidateI.Thin.ArithCountAt
import CandidateI.Thin.ArithL1
import CandidateI.Thin.ArithPsi
import CandidateI.Thin.FinalPrefix
import CandidateI.Thin.FinalShare
import CandidateI.Thin.FinalSeries
import CandidateI.Thin.FinalCount
import CandidateI.Thin.CompList
import CandidateI.Thin.CompAdapted
import CandidateI.Thin.CompShare
import CandidateI.Thin.FinalRank
import CandidateI.Thin.FinalMain
import CandidateI.Thin.ConsSteps2
import CandidateI.Thin.ConsIdent
import CandidateI.BridgeGrid
import CandidateI.CommonPrime
import CandidateI.FamMin
import CandidateI.SparsePlace
import CandidateI.SparsePlaceFirst
import CandidateI.SparsePlaceMeasure
import CandidateI.SparsePlaceRank
import CandidateI.SparsePlaceCorollary
import CandidateI.PrincipalNotation
import CandidateI.OnePlaceFinite
import CandidateI.PlaceCompositions
import CandidateI.PrincipalFamily
import CandidateI.Principal
import CandidateI.SparsePlaceControl
import CandidateI.Thin.CompObs
import CandidateI.Thin.ConsEuler
import CandidateI.Thin.ConsLifts
import CandidateI.Thin.ConsMain
import CandidateI.Thin.ConsExample
import CandidateI.Thin.ConsInv
import CandidateI.Thin.ConsPrinted
import CandidateI.Thin.TraceTest
import CandidateI.Thin.TraceScope
import CandidateI.Thin.TraceScope2
import CandidateI.Thin.TraceScope3
import CandidateI.Thin.TraceChoice
import CandidateI.GridConvex
import CandidateI.GridFunctions
import CandidateI.Thin.TraceFace
import trust.CutLib
import trust.Interfaces
import trust.WeakAbc
import trust.CutMatveev
import trust.CutSubspace
import trust.MinimalSums
import trust.InputB
import trust.PrintedB
import trust.PrintedBCheck
import trust.Bridges
import trust.CutBoth
import trust.CutPremises
import trust.EvLink
import trust.PowersLink
import trust.EvLinkThin
import trust.CommonPrimeCheck
import trust.LogLink
import trust.SparsePlaceInputs
import trust.PlaceInputs
import trust.Thin92
import trust.PrintedInputs
import trust.OnePlaceInputs
import trust.PrincipalInputs
import trust.PrintedInputsThin
import trust.Thin92Provider
import trust.LD2Check
import trust.ThirdVarying
import trust.LD3Check
import trust.Steps95
import trust.Steps95Provider
import trust.GridInputs
import trust.DescentBases
import trust.CutLib

/-!
# Dependency report of every declaration named by COV's judgments (main and staged), Article I (generated)

Generated by `research/c3/runs/388-claude-two-article-rc/work/ld/gen_staged.py`. Do not edit.
For each declaration, the `run_meta` block reports whether its closure reaches the subspace provider
and the Matveev library (as in `trust.LD3Check`), or that it is absent from this environment. Fails
unless every present declaration uses only the standard axioms. No declaration is added.
-/

namespace CandidateTrust.DepsStagedI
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
/-- The constants of the graph, those a constant uses before the constant itself. -/
def postorder (g : Std.HashMap Name (Array Name)) (roots : Array Name) : Array Name := Id.run do
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  let mut visited : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  while h : stack.size > 0 do
    let (n, done) := stack[stack.size - 1]
    stack := stack.pop
    if done then out := out.push n
    else unless visited.contains n do
      visited := visited.insert n
      stack := stack.push (n, true)
      for d in g.getD n #[] do
        unless visited.contains d do stack := stack.push (d, false)
  return out
/-- The constants whose closure, libraries included, contains a constant satisfying `base`. -/
def reaching (g : Std.HashMap Name (Array Name)) (order : Array Name) (base : Name → Bool) :
    Std.HashSet Name := Id.run do
  let mut r : Std.HashSet Name :=
    order.foldl (fun acc c => if base c then acc.insert c else acc) {}
  let mut changed := !r.isEmpty
  while changed do
    changed := false
    for n in order do
      unless r.contains n do
        if (g.getD n #[]).any fun d => r.contains d then
          r := r.insert n
          changed := true
  return r
end CandidateTrust.DepsStagedI

open Lean Meta Elab Command CandidateTrust.CutLib CandidateTrust.DepsStagedI in
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let names : Array Name := #[
    `I4Descenso.PrintedRotation.rotclasses_apply,
    `I4Base.First.noRelation,
    `CandidateI.Thin.Fam.phases_packets_ev,
    `CandidateI.Thin.Comp.thincomp_i_packets,
    `CandidateI.Thin.Comp.thincomp_ii,
    `CandidateI.Thin.Comp.thincomp_iii_abstract,
    `CandidateI.Thin.Comp.thinrank_printed,
    `CandidateI.Thin.Arith.gaplemma_one,
    `CandidateI.Thin.Arith.gaplemma_one_ultra,
    `CandidateI.Thin.Arith.gapDelta,
    `CandidateI.Thin.Arith.cInf,
    `CandidateI.Thin.Arith.cFin,
    `CandidateI.Thin.Arith.gaplemma_two,
    `CandidateI.Thin.Arith.nlogInf,
    `CandidateI.Thin.Arith.nlogFin,
    `CandidateI.Thin.Arith.finite_support_fin,
    `CandidateI.Thin.Arith.count_step_printed,
    `CandidateI.Thin.Arith.thintransfer_complex,
    `CandidateI.Thin.Arith.thintransfer_finite,
    `CandidateI.Thin.Arith.thintransfer_place,
    `CandidateI.Thin.Arith.liouville_embedding,
    `CandidateI.Thin.Arith.liouville_fin,
    `CandidateI.Thin.Arith.trunc_printed,
    `I4Base.PrimitiveSeeds.action_injective,
    `ArticleI.primitiveFree,
    `CandidateI.PascalAbstract.pascal_abstract_G,
    `CandidateI.PascalAbstract.pascal_abstract,
    `CandidateI.SmoothSeries.smooth_two_thirds,
    `CandidateI.SmoothSeries.op_action,
    `CandidateI.FacePrinted.face_printed,
    `CandidateI.FacePrinted.action_coeff,
    `CandidateTrust.LogLink.noRelation_of_printedInputB,
    `I4Base.First.Box.main,
    `I4Base.Operators.impulsePolynomial,
    `I4Base.thirdSpecializes,
    `I4Base.varyingPolynomial,
    `CandidateTrust.LogLink.third_of_printedInputB,
    `CandidateTrust.LogLink.sparse_of_printedInputB,
    `CandidateTrust.Thin92Provider.thin_provider,
    `CandidateI.Thin.Final.thin_ac_proved,
    `CandidateI.Thin.Final.Theorem92,
    `CandidateI.Thin.Final.Theorem92AC,
    `CandidateI.Thin.Final.thin_of_ev,
    `CandidateI.Thin.Final.transferBound,
    `CandidateI.Thin.Final.TransferBoundHypothesis,
    `CandidateI.Thin.Final.TransferBound,
    `CandidateI.Thin.Final.countShape,
    `CandidateI.Thin.Final.rankShape,
    `CandidateI.FacePrinted.faceLocal_printed,
    `CandidateI.PairconesPrinted.strictLocal_printed,
    `CandidateI.ShiftsPrinted.paircones_full,
    `CandidateI.ShiftsPrinted.shifts_printed,
    `CandidateI.PairconesPrinted.paircones_printed,
    `CandidateI.SparsePlace.thirdAtPlaceVarying,
    `CandidateI.SparsePlace.thirdAtPlace,
    `CandidateI.SparsePlace.thirdAtFinitePlace,
    `CandidateI.SparsePlace.seedAtPlace,
    `CandidateI.SparsePlace.measureAtPlace,
    `CandidateI.SparsePlace.symbolValue_absolute,
    `CandidateI.SparsePlace.seedAtEmbedding,
    `CandidateI.NamedCompositions.firstpowers_iota_closed,
    `CandidateI.NamedCompositions.thirdClosed,
    `CandidateI.CommonPrime.commonPrime_printed_mem,
    `CandidateI.CommonPrime.commonPrime_printed,
    `CandidateI.Thin.Cons.steps,
    `CandidateI.Thin.Cons.trace_steps,
    `CandidateI.Thin.Cons.trace_steps_finite,
    `CandidateI.Thin.Cons.steps_of_thin,
    `CandidateI.Thin.Cons.steps_of_ev,
    `CandidateI.Thin.Cons.steps_of_thin_all,
    `CandidateI.Thin.Cons.firstpowers_thin_case,
    `CandidateI.Thin.Cons.firstpowers_of_thin,
    `CandidateI.Thin.Cons.thinDilates_of_thin,
    `CandidateI.Thin.Cons.liftdegree_thin_case,
    `CandidateI.Thin.Cons.sublistsSpecialize_thin_case,
    `CandidateI.Thin.Cons.homlift_thin_case,
    `CandidateI.Thin.Cons.liftdegree_cases,
    `CandidateI.NamedCompositions.liftdegree_printed,
    `CandidateI.Thin.Cons.homlift_cases,
    `CandidateI.NamedCompositions.homlift_printed,
    `CandidateI.Thin.Cons.limitingSupport_eq_of_printed,
    `CandidateI.Thin.Cons.limitingSupport_eq_empty_iff_printed,
    `CandidateI.Thin.Fam.limSupport_closed,
    `CandidateI.Thin.Fam.lam_sup,
    `CandidateI.Thin.Cons.limitingSupport_mul_sub,
    `CandidateI.Thin.Cons.limitingSupport_monomial,
    `CandidateI.Thin.TraceTest.trace_finite_fin,
    `CandidateI.Thin.TraceTest.trace_finite,
    `CandidateI.Thin.TraceTest.trace_sub,
    `CandidateI.Thin.TraceTest.trace_finite_of_restriction,
    `CandidateI.Thin.TraceTest.trace_finite_of_monomial,
    `CandidateI.Thin.TraceTest.good_of_denominator,
    `CandidateI.Thin.TraceTest.trace_totallyDisconnected,
    `CandidateI.Thin.TraceTest.trace_finite_of_ii,
    `CandidateI.Thin.TraceTest.finite_of_components,
    `CandidateI.Thin.TraceTest.trace_rays,
    `CandidateI.Thin.TraceTest.mem_trace_of_ray,
    `CandidateI.Thin.TraceTest.xvec_smul,
    `CandidateI.Thin.Cons.steps_inverse,
    `CandidateI.Thin.Cons.trace_inverse,
    `CandidateI.Thin.Cons.listSupport_inverse,
    `CandidateI.Thin.Cons.inv_support,
    `CandidateI.PascalTriple.triples_transcendental,
    `CandidateI.PascalTriple.pascal_two_thirds_triples,
    `CandidateI.PascalMultinomial.pascal_two_thirds_printed,
    `CandidateI.PascalMultinomial.pascal_coeff,
    `CandidateI.Thin.Cons.steps_printed,
    `CandidateI.Thin.Cons.steps_symbols,
    `CandidateI.Thin.Cons.steps_printed_ev,
    `CandidateI.Thin.Cons.example_6_10_15,
    `CandidateI.PlaceCompositions.firstpowers_iota,
    `I4Base.PrimitiveSeeds.scalarValue,
    `CandidateI.Places.scalarAtPlace,
    `CandidateI.PlaceCompositions.scalar_polynomial,
    `CandidateI.PlaceCompositions.rectangle_iota,
    `CandidateI.PlaceCompositions.rectangle_iota_euler,
    `CandidateI.Thin.Cons.steps_printed_euler_ev,
    `CandidateI.Thin.Cons.steps_printed_euler,
    `CandidateI.Thin.Cons.action_single_eq,
    `CandidateI.Thin.Cons.V_action,
    `CandidateI.Thin.Cons.theta_V,
    `CandidateI.Thin.Cons.theta_basisSeed,
    `CandidateI.Thin.Cons.euler_equation,
    `CandidateI.Thin.Cons.example_6_10_15_N,
    `CandidateI.Principal.theorem_6_3,
    `CandidateTrust.Steps95Provider.steps_euler_provider,
    `CandidateTrust.Steps95Provider.steps_provider,
    `CandidateI.ValuePlace.corollary_15_4,
    `CandidateI.ValuePlace.valfinite_of_integral,
    `CandidateI.ValuePlace.theorem_B_at,
    `CandidateI.ValuePlace.integralIndependentAt_finite,
    `I6B.article_I_B,
    `CandidateI.OnePlace.onePlace_printed,
    `CandidateI.PlaceCompositions.scalar_marked,
    `CandidateI.PlaceCompositions.rectangle_small,
    `CandidateI.BridgeDescent.bandIndependence_any,
    `CandidateI.BridgeDescent.shortMeasure_any,
    `I4Descenso.shortMeasure,
    `CandidateI.BridgeDescent.scalarcells_any,
    `CandidateI.BridgeDescent.scalarcells_markOne_any,
    `CandidateI.BridgeFixed.fixedspace_printed,
    `CandidateI.BridgeFixed.mem_fixedMod_iff,
    `CandidateI.BridgeOrbit.orbit_converse_monoid,
    `CandidateI.BridgeOrbit.orbit_converse,
    `StableI.Closed.scalarSpecializes,
    `I4Base.VectorData.pair,
    `CandidateI.BridgeGrid.grid_dim2,
    `CandidateI.BridgeGrid.grid_thin,
    `CandidateI.BridgeGrid.grid_thin_rank,
    `I4Base.VectorData.dropColumns,
    `CandidateI.BridgeGrid.grid_dim2_omitted,
    `CandidateI.BridgeGrid.grid_thin_omitted,
    `CandidateI.BridgeGrid.classRank_omitted,
    `CandidateI.BridgeMark.mark_test_necessary,
    `CandidateI.Principal.theorem_9_2_introduction,
    `CandidateI.EquivCL.proposition_17_1,
    `CandidateI.A1.atPlaceVarying,
    `CandidateI.Thin.Scope.trace_two_bases,
    `CandidateI.Thin.Scope.trace_one_base,
    `CandidateI.Thin.Scope.exists_finite_trace_two_bases,
    `CandidateI.Thin.Scope3.exists_finite_trace_of_A1,
    `CandidateI.Thin.Scope2.exists_finite_trace_of_dim,
    `CandidateI.Thin.Choice.exists_finite_trace_of_A1_any,
    `CandidateI.Thin.Fam.limSupport_extend,
    `CandidateI.Thin.Final.widen_action,
    `CandidateI.Thin.Final.widen_coeff,
    `CandidateI.Thin.Fam.dil_embDomain,
    `CandidateI.GridConvex.grid_convex_marked,
    `CandidateI.GridConvex.grid_convex,
    `CandidateI.GridConvex.grid_convex_iota,
    `CandidateI.GridConvex.rowAt_apply,
    `CandidateTrust.DescentBases.bandIndependence,
    `CandidateTrust.DescentBases.toSeedBasis,
    `CandidateTrust.DescentBases.shortMeasure,
    `CandidateTrust.DescentBases.scalarcells,
    `CandidateTrust.DescentBases.scalarcells_markOne,
    `CandidateI.Thin.Scope.trace_face,
    `CandidateI.Thin.Scope.trace_face_finite,
    `CandidateI.Thin.Scope.trace_common,
    `CandidateI.Thin.Scope2.trace_point_of_dim,
    `CandidateI.Thin.Scope2.exists_trace_point_of_dim,
    `CandidateI.Thin.Choice.exists_trace_point_of_A1_any,
    `CandidateI.Thin.Choice.trace_eq_of_action_eq,
    `CandidateI.GridConvex.grid_convex_functions,
    `I4Base.VectorData.kernel,
    `I4Base.VectorData.rank,
    `CandidateTrust.DescentBases.shortMeasurePrinted,
    `CandidateTrust.DescentBases.summableInput,
    `CandidateI.BridgeDescent.summable_input,
    `CandidateI.Thin.Choice.trace_finite_iff_of_action_eq,
    `CandidateI.BridgeDescent.scalarcells_widen,
    `CandidateI.BridgeDescent.shortMeasure_printed,
    `CandidateI.NamedCompositions.pascalTwoThirds,
    `CandidateI.NamedCompositions.sublists_of_opening,
    `CandidateI.NamedCompositions.sublists_of_theoremA,
    `CandidateI.OnePlace.commonPlace,
    `CandidateI.OnePlace.longSeparation,
    `CandidateI.OnePlace.onePlace,
    `CandidateI.OnePlace.rationalBandIndependence,
    `CandidateI.OnePlace.schedule,
    `CandidateI.Principal.corollary_14_4,
    `CandidateI.Principal.corollary_14_4_measure,
    `CandidateI.Principal.corollary_17_3,
    `CandidateI.Principal.series_after_14_1,
    `CandidateI.Principal.theorem_14_1,
    `CandidateI.Principal.theorem_14_1_measure,
    `CandidateI.Principal.theorem_2_1_b,
    `CandidateI.Principal.theorem_2_1_c,
    `CandidateI.Principal.theorem_8_1_cover,
    `CandidateI.Principal.theorem_A,
    `CandidateI.SparsePlace.Control.value_transcendental]
  let provNames : List Name := [`w546447.w765667, `Check103.rational, `Check103.published,
    `I4Descenso.arithmetic]
  let provMods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let matNames : List Name := [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider,
    `Port103.realQ]
  let matMods : List Name := [`Matveev]
  let g := depGraph env names
  let order := postorder g names
  let inMods (ms : List Name) (c : Name) : Bool := match moduleOf? env c with
    | some m => ms.any (·.isPrefixOf m)
    | none => false
  let prov := reaching g order fun c => provNames.contains c || inMods provMods c
  let mat := reaching g order fun c => matNames.contains c || inMods matMods c
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := reaching g order fun c => match env.find? c with
    | some (.axiomInfo _) => !std.contains c
    | _ => false
  for n in names do
    unless env.contains n do
      logInfo m!"LD3CHECK {n} absent"
      continue
    if bad.contains n then throwError "LD3CHECK {n} uses a non-standard assumption"
    logInfo m!"LD3CHECK {n} closure=checked provider={prov.contains n} matveev={mat.contains n}"
