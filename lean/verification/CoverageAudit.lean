import Lean
import AppendixA.Compare.Image
import AppendixA.Compare.Statement
import AppendixA.Descent.Glue
import AppendixA.Hilbert.Additivity
import AppendixA.HilbertLower.Lower
import AppendixA.HilbertUpper.Upper
import AppendixA.Main
import ArticleOne.BAllZeros
import ArticleOne.BArticle
import ArticleOne.BBlocks
import ArticleOne.BContact
import ArticleOne.BCorollary
import ArticleOne.BFunction
import ArticleOne.BInfinite
import ArticleOne.BIntegral
import ArticleOne.BNormal
import ArticleOne.BPeriod
import ArticleOne.BRadius
import ArticleOne.BRank
import ArticleOne.BRecurrence
import ArticleOne.BSingle
import ArticleOne.BWeights
import ArticleOne.Endpoints
import ArticleOne.I4BaseBlocks
import ArticleOne.I4BaseExamples
import ArticleOne.I4BaseGrid
import ArticleOne.I4BaseJetRank
import ArticleOne.I4BaseJetsR4
import ArticleOne.I4BaseJointSeedBox
import ArticleOne.I4BaseLiftCleared
import ArticleOne.I4BaseMain
import ArticleOne.I4BaseMainPlace
import ArticleOne.I4BaseMod
import ArticleOne.I4BaseOperators
import ArticleOne.I4BasePrimitiveScalar
import ArticleOne.I4BasePrimitiveSeeds
import ArticleOne.I4BaseReduced
import ArticleOne.I4BaseSaving
import ArticleOne.I4BaseSeedBoxFormalOrdinary
import ArticleOne.I4BaseSeedBoxFunctions
import ArticleOne.I4BaseSeedBoxValues
import ArticleOne.I4ContactoA1Pure
import ArticleOne.I4ContactoAngleFaceSupply
import ArticleOne.I4ContactoAnglePackingEstimate
import ArticleOne.I4ContactoAngleScoreComplete
import ArticleOne.I4ContactoAngleSupply
import ArticleOne.I4ContactoDimension
import ArticleOne.I4ContactoEdge
import ArticleOne.I4ContactoFixedOrderByGrlex
import ArticleOne.I4ContactoGrlexContact
import ArticleOne.I4ContactoGrlexDifferenceMinor
import ArticleOne.I4ContactoGrlexFirstMinor
import ArticleOne.I4ContactoLocalAtPlace
import ArticleOne.I4ContactoPole
import ArticleOne.I4ContactoShort
import ArticleOne.I4ContactoTransfer51
import ArticleOne.I4DescensoCRT
import ArticleOne.I4DescensoCarry
import ArticleOne.I4DescensoCover
import ArticleOne.I4DescensoGradient
import ArticleOne.I4DescensoIndependentRoutes
import ArticleOne.I4DescensoLambertBase
import ArticleOne.I4DescensoPrefix
import ArticleOne.I4DescensoPrintedRotClasses
import ArticleOne.I4DescensoRationalBands
import ArticleOne.I4DescensoScalarDescent
import ArticleOne.I4DescensoScalarPoint
import ArticleOne.I4DescensoSchedule
import ArticleOne.I4DescensoTheorem
import ArticleOne.I4DescensoUniform
import ArticleOne.I4DispersaActual
import ArticleOne.I4DispersaAtScale
import ArticleOne.I4DispersaBasis
import ArticleOne.I4DispersaEventual
import ArticleOne.I4DispersaPrintedRatio
import ArticleOne.I4DispersaUniform
import ArticleOne.I4R4Final
import ArticleOne.I6bA2Examples
import ArticleOne.I6bA2Marked
import ArticleOne.InputB104
import ArticleOne.Run102
import ArticleOne.Subspace103
import Bridge
import CandidateI.Algebraic
import CandidateI.BridgeFixed
import CandidateI.BridgeGrid
import CandidateI.BridgeMark
import CandidateI.BridgeOrbit
import CandidateI.CommonPrime
import CandidateI.Cramer
import CandidateI.DescentMeasure
import CandidateI.Directions
import CandidateI.Enlarge
import CandidateI.EquivCL
import CandidateI.Examples
import CandidateI.FacePrinted
import CandidateI.Forms
import CandidateI.FourExamples
import CandidateI.FourMonomial
import CandidateI.GridConvex
import CandidateI.GridFunctions
import CandidateI.Inclusion
import CandidateI.Increments
import CandidateI.IncrementsAll
import CandidateI.LambertForm
import CandidateI.Lifts
import CandidateI.Moved
import CandidateI.MovedPoints
import CandidateI.MovedPointsComplex
import CandidateI.MovedPointsRoots
import CandidateI.Nested
import CandidateI.OnePlaceFinite
import CandidateI.Orbits
import CandidateI.PairconesPrinted
import CandidateI.PascalAbstract
import CandidateI.PascalMultinomial
import CandidateI.PascalTriple
import CandidateI.Petridis
import CandidateI.PlaceCompositions
import CandidateI.Places
import CandidateI.Powers
import CandidateI.PowersCases
import CandidateI.Principal
import CandidateI.RotDiff
import CandidateI.RotDiffTwo
import CandidateI.Scales
import CandidateI.SmoothLambert
import CandidateI.SmoothSeries
import CandidateI.SparsePlaceCorollary
import CandidateI.SparsePlaceRank
import CandidateI.Thin.ArithCount
import CandidateI.Thin.ArithGap
import CandidateI.Thin.ArithTrunc
import CandidateI.Thin.CompAdapted
import CandidateI.Thin.CompClasses
import CandidateI.Thin.CompDim
import CandidateI.Thin.CompExpand
import CandidateI.Thin.CompFinal
import CandidateI.Thin.CompFinal2
import CandidateI.Thin.CompIii
import CandidateI.Thin.CompIndep
import CandidateI.Thin.CompLevels
import CandidateI.Thin.CompLin
import CandidateI.Thin.CompList
import CandidateI.Thin.CompMonoWord
import CandidateI.Thin.CompObs
import CandidateI.Thin.CompOrder
import CandidateI.Thin.CompOrderT
import CandidateI.Thin.CompPkData
import CandidateI.Thin.CompPrinted
import CandidateI.Thin.CompPrinted2
import CandidateI.Thin.CompRank
import CandidateI.Thin.CompRankPk
import CandidateI.Thin.CompRows
import CandidateI.Thin.CompScale
import CandidateI.Thin.CompSeries
import CandidateI.Thin.CompShare
import CandidateI.Thin.CompTails
import CandidateI.Thin.CompTwist
import CandidateI.Thin.CompWords
import CandidateI.Thin.ConsBase
import CandidateI.Thin.ConsEuler
import CandidateI.Thin.ConsExample
import CandidateI.Thin.ConsIdent
import CandidateI.Thin.ConsInv
import CandidateI.Thin.ConsLifts
import CandidateI.Thin.ConsMain
import CandidateI.Thin.ConsPowers
import CandidateI.Thin.ConsPrinted
import CandidateI.Thin.ConsSteps2
import CandidateI.Thin.FamDiv
import CandidateI.Thin.Families
import CandidateI.Thin.FinalBasis
import CandidateI.Thin.FinalCount
import CandidateI.Thin.FinalMain
import CandidateI.Thin.FinalRank
import CandidateI.Thin.FinalStatement
import CandidateI.Thin.FinalTransfer
import CandidateI.Thin.Graded
import CandidateI.Thin.Invariance
import CandidateI.Thin.InvarianceS
import CandidateI.Thin.Moments
import CandidateI.Thin.NoRelations
import CandidateI.Thin.Observe
import CandidateI.Thin.PacketClasses
import CandidateI.Thin.Packets
import CandidateI.Thin.PhasePack
import CandidateI.Thin.PhasesFam
import CandidateI.Thin.Rank
import CandidateI.Thin.ThinComp
import CandidateI.Thin.ThinPhase
import CandidateI.Thin.Timing
import CandidateI.Thin.TraceChoice
import CandidateI.Thin.TraceFace
import CandidateI.Thin.TraceScope
import CandidateI.Thin.TraceScope2
import CandidateI.Thin.TraceScope3
import CandidateI.Thin.TraceTest
import CandidateI.Torsion
import CandidateI.TwoForms
import CandidateI.ValuePlaceIndep
import CandidateI.ValuePlaceMain
import CandidateI.Width
import CandidateI.ZeroSlope
import CandidateII.Bridge.Corollaries
import CandidateII.Bridge.Derivatives
import CandidateII.Bridge.FixedParameter
import CandidateII.Bridge.Hyper
import CandidateII.Bridge.LocNonzero
import CandidateII.Bridge.Twin
import CandidateII.Mixed.ConstActual
import CandidateII.Mixed.ConstLevels
import CandidateII.Mixed.ConstZeroGeneric
import CandidateII.Mixed.Constants56
import CandidateII.Mixed.Dirichlet
import CandidateII.Mixed.Gluing
import CandidateII.Mixed.Independence
import CandidateII.Mixed.Integrality
import CandidateII.Mixed.JointActual
import CandidateII.Mixed.JointFull
import CandidateII.Mixed.JointLevels
import CandidateII.Mixed.JointZero
import CandidateII.Mixed.Main56
import CandidateII.Mixed.Rows
import CandidateII.Mixed.ScalarInduction
import CandidateII.Mixed.Specialization
import CandidateII.Mixed.Statement
import CandidateII.Mixed.Tower
import CandidateII.Mixed.Values
import CandidateII.Mixed.WireReduce
import Common.Degree
import Core.Apps187
import Core.Apps204
import Core.Assemble245
import Core.Bounds
import Core.Bridge
import Core.Clearing208
import Core.Coeff166
import Core.Column157
import Core.Criterion193
import Core.Curve174
import Core.Cycle175
import Core.Defs175
import Core.Density190
import Core.Depth228
import Core.Dichotomy271
import Core.Direct230
import Core.Disc178
import Core.Easy177
import Core.Example216
import Core.Example218
import Core.Failure198
import Core.Frozen
import Core.Full174
import Core.Generic241
import Core.Ghost118
import Core.Height
import Core.Independent261
import Core.JetRows
import Core.Jets
import Core.Join194
import Core.Labels153
import Core.Locus189
import Core.MahlerII.Norm.Index
import Core.Main204
import Core.Matrix157
import Core.MatrixMore157
import Core.Moore164
import Core.Nodes120
import Core.Nonperiod218
import Core.Parts258
import Core.Paths178
import Core.Pivot
import Core.Place119
import Core.Printed174
import Core.Project164
import Core.Rank263
import Core.Recover214
import Core.Return157
import Core.Return169
import Core.Return171
import Core.Return172
import Core.Return175
import Core.Return176
import Core.Return179
import Core.Return180
import Core.Return195
import Core.Return222
import Core.Scale211
import Core.Skeleton150
import Core.Soluble218
import Core.Solution
import Core.Solve161
import Core.Special177
import Core.Test157
import Core.Total226
import Core.Tri121
import Core.Unique157
import Core.Value231
import Core.WittConcrete
import Core.World155
import Exact.Characters
import Exact.Convergence
import Exact.Coordinates
import Exact.Divisibility
import Exact.DropPrime
import Exact.EdgeBand
import Exact.FastDescent
import Exact.Gap
import Exact.Growth
import Exact.IndependentRotations
import Exact.NormalForm
import Exact.Pascal
import Exact.Rectangles
import Exact.Seeds
import FilterCarries
import FirstPowers
import IntegralBasis
import JetRank
import Joint
import Mathlib.NumberTheory.Chebyshev
import Matveev.Statement
import PowerBasis
import SmithLinear
import StableI.Closures
import StableI.Face.Chain
import StableI.Face.ChainFinal
import StableI.Face.Dominance
import StableI.Face.RayMultipliers
import StableII.Cut
import StableII.Projection
import Symbols
import TwoBases
import trust.DescentBases
import trust.LogLink
import trust.Steps95Provider
import trust.Thin92Provider

/-!
# Audit of the declarations cited in the coverage tables

The same check as `PublicAudit.lean`, for every declaration of the column `lean_decls` of `coverage/*.tsv`. It prints one line
`COVERED <name> | <kind> | <axioms> | <third-party proofs reached>`. The build fails if a cited name does not exist or if it uses an
axiom other than `propext`, `Classical.choice`, `Quot.sound`. Whether the statement is the printed one is not decided here.
-/

open Lean Elab Command

namespace CoverageAudit

def names0 : List Name := [
  `A160.bezoutStatement,
  `A163.mu_le_one_of_dimN_zero,
  `A163.mu_ne_top,
  `A167.compareStatement,
  `A167.sub_notMem_of_mu,
  `A173.hilbertUpper,
  `A186.hilbertLower,
  `A192.estimate,
  `A192.estimateLog,
  `AffineElimination.affine_elimination,
  `ArticleI.Manuscript.tiedFilterShifts,
  `ArticleI.converges,
  `ArticleI.dropPrime,
  `ArticleI.edgeBand,
  `ArticleI.fastPrecision,
  `ArticleI.finiteExpression,
  `ArticleI.gridRank,
  `ArticleI.growthSolution,
  `ArticleI.independentRotations,
  `ArticleI.integralBasis,
  `ArticleI.multiplicativeCriterion,
  `ArticleI.pascalG,
  `ArticleI.pascalRectangles,
  `ArticleI.pascalUnique,
  `ArticleI.positiveStep,
  `ArticleI.primitiveCriterion,
  `ArticleI.primitiveFree,
  `ArticleI.scalarRational,
  `ArticleI.sectionFamily,
  `ArticleI.seedCriterion,
  `ArticleI.separatedNonzero,
  `BetaI.Bridge.localOfPlane,
  `BetaI.FirstPowers.firstPowers,
  `BetaI.PowerBasis.atPlace,
  `BetaI.Symbols.ofFractions,
  `BetaI.TwoBases.coneLocalAtPlace,
  `BetaI.TwoBases.faceLocalAtPlace,
  `BetaI.TwoBases.supportOfTranslates,
  `BetaII.JetRank.rank_formula,
  `BetaII.JetRank.rank_jump,
  `BetaII.SmithLinear.finrank_shift,
  `BetaII.SmithLinear.finrank_shift_changes,
  `CandidateI.A1.atPlace,
  `CandidateI.A1.atPlaceVarying,
  `CandidateI.A1.complex,
  `CandidateI.A1.complexVarying,
  `CandidateI.A1.diffspan,
  `CandidateI.A1.ofDenominators,
  `CandidateI.A1.twoMonomials,
  `CandidateI.A1.twoVariables,
  `CandidateI.Algebraic.exists_dvd_aeval,
  `CandidateI.Algebraic.support_aeval_pair,
  `CandidateI.Algebraic.twoMonomial_multiple,
  `CandidateI.BridgeDescent.summable_input,
  `CandidateI.BridgeFixed.fixedspace_printed,
  `CandidateI.BridgeFixed.mem_fixedMod_iff,
  `CandidateI.BridgeGrid.classRank_omitted,
  `CandidateI.BridgeMark.mark_test_necessary,
  `CandidateI.BridgeOrbit.orbit_converse,
  `CandidateI.BridgeOrbit.orbit_converse_monoid,
  `CandidateI.CommonPrime.commonPrime_printed,
  `CandidateI.CommonPrime.commonPrime_printed_mem,
  `CandidateI.Enlarge.diffSpace_rename,
  `CandidateI.Enlarge.dim_of_operator_any,
  `CandidateI.Enlarge.finrank_diffSpace_rename_eq,
  `CandidateI.Enlarge.iff_operator_printed,
  `CandidateI.EquivCL.proposition_17_1,
  `CandidateI.Examples.not_three,
  `CandidateI.Examples.not_two_dilations,
  `CandidateI.Examples.twobases_Q_ne_zero,
  `CandidateI.Examples.twobases_product,
  `CandidateI.Examples.twobases_rational,
  `CandidateI.Examples.twobases_zero,
  `CandidateI.FacePrinted.action_coeff,
  `CandidateI.FacePrinted.faceLocal_printed,
  `CandidateI.FacePrinted.face_printed,
  `CandidateI.Forms.equations_of_clearing,
  `CandidateI.Forms.span_lcm,
  `CandidateI.Forms.twodirections,
  `CandidateI.FourExamples.b_of_a,
  `CandidateI.FourExamples.diffSpace_monomial_mul,
  `CandidateI.FourExamples.diffSpan_monomial_mul,
  `CandidateI.FourExamples.ex1_b,
  `CandidateI.FourExamples.ex1_not_a,
  `CandidateI.FourExamples.ex2_c,
  `CandidateI.FourExamples.ex2_not_b,
  `CandidateI.FourExamples.ex3_delta,
  `CandidateI.FourExamples.ex3_not_c,
  `CandidateI.GridConvex.grid_convex,
  `CandidateI.GridConvex.grid_convex_functions,
  `CandidateI.GridConvex.grid_convex_iota,
  `CandidateI.GridConvex.grid_convex_marked,
  `CandidateI.GridConvex.rowAt_apply,
  `CandidateI.Inclusion.diffspan,
  `CandidateI.Inclusion.dim_of_equations,
  `CandidateI.Increments.incrementtests,
  `CandidateI.Increments.index_eq_exp,
  `CandidateI.IncrementsAll.incrementtests_all,
  `CandidateI.LambertForm.card_smooth_divisors,
  `CandidateI.LambertForm.hasSum_lambert,
  `CandidateI.LambertForm.smoothlambert_half,
  `CandidateI.LambertForm.smoothlambert_printed,
  `CandidateI.Lifts.homlift,
  `CandidateI.Lifts.homogeneousOfLifts,
  `CandidateI.Lifts.liftdegree,
  `CandidateI.Lifts.specializes,
  `CandidateI.Lifts.twoDirections_of_varying,
  `CandidateI.Moved.moved,
  `CandidateI.Moved.transcendental_value,
  `CandidateI.MovedPoints.coeff_rat,
  `CandidateI.MovedPoints.movedpoints_four,
  `CandidateI.MovedPoints.movedpoints_one,
  `CandidateI.MovedPoints.movedpoints_one_printed,
  `CandidateI.MovedPoints.movedpoints_three,
  `CandidateI.MovedPoints.root_mem_range,
  `CandidateI.MovedPoints.transcendental_congr,
  `CandidateI.MovedPoints.values_rescale,
  `CandidateI.Nested.one,
  `CandidateI.Nested.persist,
  `CandidateI.OnePlace.onePlace_printed,
  `CandidateI.Orbits.orbit_iff,
  `CandidateI.Orbits.orbit_iff_monoid,
  `CandidateI.Orbits.orbit_relation,
  `CandidateI.PairconesPrinted.strictLocal_printed,
  `CandidateI.PascalAbstract.pascal_abstract,
  `CandidateI.PascalAbstract.pascal_abstract_G,
  `CandidateI.PascalMultinomial.pascal_coeff,
  `CandidateI.PascalMultinomial.pascal_two_thirds_printed,
  `CandidateI.PascalTriple.pascal_two_thirds_triples,
  `CandidateI.PascalTriple.triples_transcendental,
  `CandidateI.Petridis.iterate_le,
  `CandidateI.Petridis.lower_bound,
  `CandidateI.Petridis.sum_maps,
  `CandidateI.PlaceCompositions.firstpowers_iota,
  `CandidateI.PlaceCompositions.rectangle_iota,
  `CandidateI.PlaceCompositions.rectangle_iota_euler,
  `CandidateI.PlaceCompositions.rectangle_small,
  `CandidateI.PlaceCompositions.scalar_marked,
  `CandidateI.PlaceCompositions.scalar_polynomial,
  `CandidateI.Places.absolute,
  `CandidateI.Places.atPlaceValues,
  `CandidateI.Places.atPlaceVaryingValues,
  `CandidateI.Places.scalarAtPlace,
  `CandidateI.Places.scalarComplex,
  `CandidateI.Powers.basis_atPlace,
  `CandidateI.Powers.ideal_atPlace,
  `CandidateI.PowersCases.basis_of,
  `CandidateI.PowersCases.degree_of,
  `CandidateI.PowersCases.ideal_of,
  `CandidateI.Principal.theorem_6_3,
  `CandidateI.Principal.theorem_9_2_introduction,
  `CandidateI.RotDiff.allowed_geom,
  `CandidateI.RotDiff.rotdiff,
  `CandidateI.RotDiff.rotdiff_solution,
  `CandidateI.RotDiffTwo.along_seedSpace,
  `CandidateI.RotDiffTwo.coeff_D,
  `CandidateI.RotDiffTwo.coeff_F,
  `CandidateI.RotDiffTwo.moved_step,
  `CandidateI.RotDiffTwo.rotdiff_two,
  `CandidateI.Scales.coeff_last,
  `CandidateI.Scales.exists_cols,
  `CandidateI.Scales.last_bound,
  `CandidateI.Scales.timing,
  `CandidateI.Scales.transfer,
  `CandidateI.Scales.tree,
  `CandidateI.Scales.two_bound,
  `CandidateI.SmoothLambert.TS_eq,
  `CandidateI.SmoothLambert.smoothlambert,
  `CandidateI.SmoothLambert.smoothlambert_all,
  `CandidateI.SmoothLambert.weightClasses,
  `CandidateI.SmoothSeries.op_action,
  `CandidateI.SmoothSeries.smooth_two_thirds,
  `CandidateI.SparsePlace.measureAtPlace,
  `CandidateI.SparsePlace.seedAtEmbedding,
  `CandidateI.SparsePlace.seedAtPlace,
  `CandidateI.SparsePlace.symbolValue_absolute,
  `CandidateI.SparsePlace.thirdAtFinitePlace,
  `CandidateI.SparsePlace.thirdAtPlace,
  `CandidateI.SparsePlace.thirdAtPlaceVarying,
  `CandidateI.Thin.Arith.cFin,
  `CandidateI.Thin.Arith.cInf,
  `CandidateI.Thin.Arith.choose_sub_le,
  `CandidateI.Thin.Arith.conditions_le,
  `CandidateI.Thin.Arith.count_margin,
  `CandidateI.Thin.Arith.count_step,
  `CandidateI.Thin.Arith.count_step_printed,
  `CandidateI.Thin.Arith.finite_support_fin,
  `CandidateI.Thin.Arith.floor_exp,
  `CandidateI.Thin.Arith.gapDelta,
  `CandidateI.Thin.Arith.gaplemma_one,
  `CandidateI.Thin.Arith.gaplemma_one_ultra,
  `CandidateI.Thin.Arith.gaplemma_two,
  `CandidateI.Thin.Arith.nlogFin,
  `CandidateI.Thin.Arith.nlogInf,
  `CandidateI.Thin.Arith.trunc_clear,
  `CandidateI.Thin.Arith.trunc_eventually,
  `CandidateI.Thin.Arith.trunc_large,
  `CandidateI.Thin.Arith.trunc_printed,
  `CandidateI.Thin.Choice.exists_finite_trace_of_A1_any,
  `CandidateI.Thin.Choice.exists_trace_point_of_A1_any]

def names1 : List Name := [
  `CandidateI.Thin.Choice.trace_eq_of_action_eq,
  `CandidateI.Thin.Choice.trace_finite_iff_of_action_eq,
  `CandidateI.Thin.Comp.DilExp,
  `CandidateI.Thin.Comp.DilExp.comb,
  `CandidateI.Thin.Comp.DilExp.restrict,
  `CandidateI.Thin.Comp.DilExp.supp,
  `CandidateI.Thin.Comp.DilExp.supp_sub,
  `CandidateI.Thin.Comp.Dlam_mem_words,
  `CandidateI.Thin.Comp.Vlev_mul,
  `CandidateI.Thin.Comp.Vlev_supp,
  `CandidateI.Thin.Comp.act_X0copy_le,
  `CandidateI.Thin.Comp.action_solution,
  `CandidateI.Thin.Comp.card_le_finrank_of_li,
  `CandidateI.Thin.Comp.card_sym_option,
  `CandidateI.Thin.Comp.choose_eventually,
  `CandidateI.Thin.Comp.claim_classes,
  `CandidateI.Thin.Comp.clean_of_rot_diff,
  `CandidateI.Thin.Comp.clean_sub_wit,
  `CandidateI.Thin.Comp.clear_eval,
  `CandidateI.Thin.Comp.clear_undo,
  `CandidateI.Thin.Comp.coeff_prefix,
  `CandidateI.Thin.Comp.diagMap,
  `CandidateI.Thin.Comp.diff_prod_mem,
  `CandidateI.Thin.Comp.dim_X0,
  `CandidateI.Thin.Comp.dim_act_le,
  `CandidateI.Thin.Comp.dvd_of_valuation,
  `CandidateI.Thin.Comp.eval_txProd,
  `CandidateI.Thin.Comp.expo_inj,
  `CandidateI.Thin.Comp.finrank_span_ob_comp,
  `CandidateI.Thin.Comp.finrank_span_ob_pk,
  `CandidateI.Thin.Comp.fixedClasses_of_fixedMod,
  `CandidateI.Thin.Comp.fixedMod_of_fixedClasses,
  `CandidateI.Thin.Comp.graded_commute,
  `CandidateI.Thin.Comp.hrep_of_supp,
  `CandidateI.Thin.Comp.le_of_lt_floor_succ,
  `CandidateI.Thin.Comp.li_of_basis_inj,
  `CandidateI.Thin.Comp.linearIndependent_block,
  `CandidateI.Thin.Comp.ob_indep_order,
  `CandidateI.Thin.Comp.ob_mul,
  `CandidateI.Thin.Comp.ob_twist,
  `CandidateI.Thin.Comp.one_le_of_X_dvd,
  `CandidateI.Thin.Comp.order_of_data,
  `CandidateI.Thin.Comp.order_tails,
  `CandidateI.Thin.Comp.pf_props,
  `CandidateI.Thin.Comp.pk_props,
  `CandidateI.Thin.Comp.polyP_ne_zero,
  `CandidateI.Thin.Comp.polyQ_degrees,
  `CandidateI.Thin.Comp.polyQ_ne_zero,
  `CandidateI.Thin.Comp.pre_gT,
  `CandidateI.Thin.Comp.range_eventually,
  `CandidateI.Thin.Comp.rankShape_of_adapted,
  `CandidateI.Thin.Comp.rho_spec,
  `CandidateI.Thin.Comp.rows_of_ob,
  `CandidateI.Thin.Comp.scales_eventually,
  `CandidateI.Thin.Comp.share_core,
  `CandidateI.Thin.Comp.share_of_section,
  `CandidateI.Thin.Comp.small_val_of_not_dvd,
  `CandidateI.Thin.Comp.spanM_le_words,
  `CandidateI.Thin.Comp.tailB,
  `CandidateI.Thin.Comp.tailB_comb,
  `CandidateI.Thin.Comp.tailB_witness,
  `CandidateI.Thin.Comp.tails_hfT,
  `CandidateI.Thin.Comp.tails_hyT,
  `CandidateI.Thin.Comp.tauP,
  `CandidateI.Thin.Comp.thincomp_i,
  `CandidateI.Thin.Comp.thincomp_i_packets,
  `CandidateI.Thin.Comp.thincomp_ii,
  `CandidateI.Thin.Comp.thincomp_iii_abstract,
  `CandidateI.Thin.Comp.thinrank_abstract,
  `CandidateI.Thin.Comp.thinrank_list,
  `CandidateI.Thin.Comp.thinrank_order,
  `CandidateI.Thin.Comp.thinrank_packets,
  `CandidateI.Thin.Comp.thinrank_printed,
  `CandidateI.Thin.Comp.thinrank_scale,
  `CandidateI.Thin.Comp.thinrank_tails,
  `CandidateI.Thin.Comp.tupleInput_adapted,
  `CandidateI.Thin.Comp.tuple_indep,
  `CandidateI.Thin.Comp.twist_incl,
  `CandidateI.Thin.Comp.undo_txProd,
  `CandidateI.Thin.Comp.val_eventually,
  `CandidateI.Thin.Comp.wit_ge_B,
  `CandidateI.Thin.Comp.word_mem_iter,
  `CandidateI.Thin.Cons.V_action,
  `CandidateI.Thin.Cons.action_single_eq,
  `CandidateI.Thin.Cons.euler_equation,
  `CandidateI.Thin.Cons.example_6_10_15,
  `CandidateI.Thin.Cons.example_6_10_15_N,
  `CandidateI.Thin.Cons.firstpowers_of_thin,
  `CandidateI.Thin.Cons.firstpowers_thin_case,
  `CandidateI.Thin.Cons.homlift_cases,
  `CandidateI.Thin.Cons.homlift_thin_case,
  `CandidateI.Thin.Cons.inv_support,
  `CandidateI.Thin.Cons.liftdegree_cases,
  `CandidateI.Thin.Cons.liftdegree_thin_case,
  `CandidateI.Thin.Cons.limitingSupport_eq_empty_iff_printed,
  `CandidateI.Thin.Cons.limitingSupport_eq_of_printed,
  `CandidateI.Thin.Cons.limitingSupport_monomial,
  `CandidateI.Thin.Cons.limitingSupport_mul_sub,
  `CandidateI.Thin.Cons.listSupport_inverse,
  `CandidateI.Thin.Cons.rankAndIdeal_of_partA,
  `CandidateI.Thin.Cons.steps_inverse,
  `CandidateI.Thin.Cons.steps_printed_euler,
  `CandidateI.Thin.Cons.steps_symbols,
  `CandidateI.Thin.Cons.sublistsSpecialize_thin_case,
  `CandidateI.Thin.Cons.theta_V,
  `CandidateI.Thin.Cons.theta_basisSeed,
  `CandidateI.Thin.Cons.thinDilates_of_thin,
  `CandidateI.Thin.Cons.trace_comp,
  `CandidateI.Thin.Cons.trace_inverse,
  `CandidateI.Thin.Cons.trace_mono,
  `CandidateI.Thin.Cons.trace_sub_of_mul,
  `CandidateI.Thin.Fam.FamChoice,
  `CandidateI.Thin.Fam.bS_Dfun,
  `CandidateI.Thin.Fam.dil_embDomain,
  `CandidateI.Thin.Fam.eventually_mem,
  `CandidateI.Thin.Fam.famChoice_exists,
  `CandidateI.Thin.Fam.fam_compact,
  `CandidateI.Thin.Fam.fam_disjoint,
  `CandidateI.Thin.Fam.fam_i,
  `CandidateI.Thin.Fam.fam_ii,
  `CandidateI.Thin.Fam.fam_ii_all,
  `CandidateI.Thin.Fam.fam_iii,
  `CandidateI.Thin.Fam.lam_sup,
  `CandidateI.Thin.Fam.limSupport,
  `CandidateI.Thin.Fam.limSupport_closed,
  `CandidateI.Thin.Fam.limSupport_compact,
  `CandidateI.Thin.Fam.limSupport_extend,
  `CandidateI.Thin.Fam.phases_fam,
  `CandidateI.Thin.Fam.phases_packets_ev,
  `CandidateI.Thin.Fam.phases_packets_fam,
  `CandidateI.Thin.Final.Theorem92,
  `CandidateI.Thin.Final.Theorem92AC,
  `CandidateI.Thin.Final.TransferBound,
  `CandidateI.Thin.Final.TransferBoundHypothesis,
  `CandidateI.Thin.Final.countShape,
  `CandidateI.Thin.Final.rankShape,
  `CandidateI.Thin.Final.thin_ac_proved,
  `CandidateI.Thin.Final.thin_of_ev,
  `CandidateI.Thin.Final.transferBound,
  `CandidateI.Thin.Final.widen_action,
  `CandidateI.Thin.Final.widen_coeff,
  `CandidateI.Thin.Scope.trace_common,
  `CandidateI.Thin.Scope.trace_face,
  `CandidateI.Thin.Scope.trace_face_finite,
  `CandidateI.Thin.Scope.trace_one_base,
  `CandidateI.Thin.Scope.trace_two_bases,
  `CandidateI.Thin.Scope2.exists_finite_trace_of_dim,
  `CandidateI.Thin.Scope2.exists_trace_point_of_dim,
  `CandidateI.Thin.Scope2.trace_point_of_dim,
  `CandidateI.Thin.Scope3.exists_finite_trace_of_A1,
  `CandidateI.Thin.TraceTest.finite_of_components,
  `CandidateI.Thin.TraceTest.good_of_denominator,
  `CandidateI.Thin.TraceTest.mem_trace_of_ray,
  `CandidateI.Thin.TraceTest.trace_finite,
  `CandidateI.Thin.TraceTest.trace_finite_fin,
  `CandidateI.Thin.TraceTest.trace_finite_of_ii,
  `CandidateI.Thin.TraceTest.trace_finite_of_monomial,
  `CandidateI.Thin.TraceTest.trace_finite_of_restriction,
  `CandidateI.Thin.TraceTest.trace_rays,
  `CandidateI.Thin.TraceTest.trace_sub,
  `CandidateI.Thin.TraceTest.trace_totallyDisconnected,
  `CandidateI.Thin.TraceTest.xvec_smul,
  `CandidateI.Thin.choose_lower,
  `CandidateI.Thin.exponent_eq,
  `CandidateI.Thin.fourth,
  `CandidateI.Thin.many_large,
  `CandidateI.Thin.no_relations,
  `CandidateI.Thin.nr_of_noBad,
  `CandidateI.Thin.packet_closed,
  `CandidateI.Thin.packet_distinct,
  `CandidateI.Thin.packet_far,
  `CandidateI.Thin.packets,
  `CandidateI.Thin.paley,
  `CandidateI.Thin.phases,
  `CandidateI.Thin.phases_packets,
  `CandidateI.Thin.rank_after_compression,
  `CandidateI.Thin.rank_chain,
  `CandidateI.Thin.rank_explicit,
  `CandidateI.Thin.second,
  `CandidateI.Thin.small_eventually,
  `CandidateI.Timing.abs_det_le,
  `CandidateI.Timing.coeff_lower,
  `CandidateI.Timing.coeff_upper,
  `CandidateI.Timing.cramer_coeff,
  `CandidateI.Timing.prod_dvd_det,
  `CandidateI.Torsion.transcendental_complex,
  `CandidateI.Torsion.transcendental_value,
  `CandidateI.TwoForms.operator_of_dim,
  `CandidateI.TwoForms.twoOp_eq_iterate,
  `CandidateI.TwoForms.twoOp_index,
  `CandidateI.ValuePlace.corollary_15_4,
  `CandidateI.ValuePlace.integralIndependentAt_finite,
  `CandidateI.ValuePlace.theorem_B_at,
  `CandidateI.ValuePlace.valfinite_of_integral,
  `CandidateI.Width.const_of_dvd,
  `CandidateI.Width.diffSpace_le_span,
  `CandidateI.Width.diffSpan_eq_span,
  `CandidateI.Width.finrank_diffSpace_rename,
  `CandidateI.Width.mem_diffSpace_of_dvd,
  `CandidateI.Width.mem_diffSpan_of_dvd]

def names2 : List Name := [
  `CandidateI.Width.span_support_eq_iSup,
  `CandidateI.Width.width_mul,
  `CandidateI.ZeroSlope.zeroSlope,
  `CandidateI.ZeroSlope.zeroSlope_rot,
  `CandidateII.Bridge.abstract_exists,
  `CandidateII.Bridge.abstract_holomorphic,
  `CandidateII.Bridge.comparison_same_index,
  `CandidateII.Bridge.cor11_euler,
  `CandidateII.Bridge.cor11_holomorphic,
  `CandidateII.Bridge.cor11_ordinary,
  `CandidateII.Bridge.cor12_euler,
  `CandidateII.Bridge.cor12_holomorphic,
  `CandidateII.Bridge.cor12_ordinary,
  `CandidateII.Bridge.cor12_values,
  `CandidateII.Bridge.d_ne_zero_of_longer,
  `CandidateII.Bridge.d_ne_zero_of_pair,
  `CandidateII.Bridge.derivatives_iff,
  `CandidateII.Bridge.derivatives_iff_with,
  `CandidateII.Bridge.euler_value,
  `CandidateII.Bridge.hypertranscendental,
  `CandidateII.Bridge.localAt_of_tests,
  `CandidateII.Bridge.log_solution,
  `CandidateII.Bridge.main_ordinary,
  `CandidateII.Bridge.mixed_family,
  `CandidateII.Bridge.mixed_family_universal,
  `CandidateII.Bridge.no_differential_equation,
  `CandidateII.Bridge.nonzero_i,
  `CandidateII.Bridge.nonzero_ii,
  `CandidateII.Bridge.nonzero_last,
  `CandidateII.Bridge.r1_iff_distinct,
  `CandidateII.Bridge.r1_of_single,
  `CandidateII.Bridge.tests_iff,
  `CandidateII.Bridge.tests_swapAt,
  `CandidateII.Bridge.twin_example,
  `CandidateII.Bridge.twin_value,
  `CandidateII.Bridge.worked_adjoin,
  `CandidateII.Bridge.worked_adjoin_numbers,
  `CandidateII.Bridge.worked_holomorphic,
  `CandidateII.Mixed.ConstEq,
  `CandidateII.Mixed.ConstEq.symbol,
  `CandidateII.Mixed.Label,
  `CandidateII.Mixed.PolyBounded.summable,
  `CandidateII.Mixed.Ser_chain,
  `CandidateII.Mixed.Theorem56,
  `CandidateII.Mixed.U,
  `CandidateII.Mixed.U_chain,
  `CandidateII.Mixed.W,
  `CandidateII.Mixed.algebraicIndependent_of_rows,
  `CandidateII.Mixed.back,
  `CandidateII.Mixed.constTuple_eq,
  `CandidateII.Mixed.const_actual_generic,
  `CandidateII.Mixed.const_reduction,
  `CandidateII.Mixed.const_witt_generic,
  `CandidateII.Mixed.const_zero_generic,
  `CandidateII.Mixed.constants_complex,
  `CandidateII.Mixed.constants_finite,
  `CandidateII.Mixed.constants_padic,
  `CandidateII.Mixed.eq_sol,
  `CandidateII.Mixed.ev_W_expand,
  `CandidateII.Mixed.gluing_exclusion,
  `CandidateII.Mixed.graded_generic,
  `CandidateII.Mixed.independent_W,
  `CandidateII.Mixed.integral_W_const,
  `CandidateII.Mixed.integral_divided_differences,
  `CandidateII.Mixed.integral_sol,
  `CandidateII.Mixed.joint_actual_generic,
  `CandidateII.Mixed.joint_actual_scalar,
  `CandidateII.Mixed.joint_generic_of_scalar,
  `CandidateII.Mixed.joint_genericity_of_tests,
  `CandidateII.Mixed.joint_scalar_frame,
  `CandidateII.Mixed.joint_zero_generic,
  `CandidateII.Mixed.label_mul,
  `CandidateII.Mixed.letters_newton,
  `CandidateII.Mixed.mixed_weights_complex,
  `CandidateII.Mixed.mixed_weights_finite,
  `CandidateII.Mixed.newton_diag_ne_zero,
  `CandidateII.Mixed.op_injective,
  `CandidateII.Mixed.polyBounded_W,
  `CandidateII.Mixed.relation_of_dependence,
  `CandidateII.Mixed.sol_eq,
  `CandidateII.Mixed.terminal_column,
  `CandidateII.Mixed.toSeries_op_mul,
  `CandidateII.Mixed.toSeries_sol,
  `CandidateII.Mixed.tower_closed,
  `CandidateII.Mixed.transport_complex,
  `CandidateII.Mixed.transport_finite,
  `CandidateII.Mixed.wImage,
  `CandidateII.Mixed.wImage_independent,
  `CandidateTrust.DescentBases.bandIndependence,
  `CandidateTrust.DescentBases.scalarcells,
  `CandidateTrust.DescentBases.scalarcells_markOne,
  `CandidateTrust.DescentBases.shortMeasure,
  `CandidateTrust.DescentBases.shortMeasurePrinted,
  `CandidateTrust.DescentBases.summableInput,
  `CandidateTrust.DescentBases.toSeedBasis,
  `CandidateTrust.LogLink.noRelation_of_printedInputB,
  `CandidateTrust.LogLink.sparse_of_printedInputB,
  `CandidateTrust.LogLink.third_of_printedInputB,
  `CandidateTrust.Steps95Provider.steps_euler_provider,
  `CandidateTrust.Steps95Provider.steps_provider,
  `CandidateTrust.Thin92Provider.thin_provider,
  `Chebyshev.psi_eq_log_lcmUpto,
  `Chebyshev.psi_ge,
  `Chebyshev.psi_sub_theta_le_mul_sqrt,
  `Chebyshev.theta_eq_sum_primesLE_log,
  `Chebyshev.theta_le_log4_mul_x,
  `Check103.minimal,
  `I4Base.First.Box.main,
  `I4Base.Moduli.residues,
  `I4Base.Moduli.saving,
  `I4Base.Moduli.spMod,
  `I4Base.Operators.eulerRankIdeal,
  `I4Base.Operators.functions,
  `I4Base.Operators.impulsePolynomial,
  `I4Base.Operators.markedRank,
  `I4Base.Operators.onePlaceAt,
  `I4Base.Operators.ordinaryRankGenerators,
  `I4Base.PrimitiveSeeds.action_injective,
  `I4Base.PrimitiveSeeds.scalarAfterEnlargement,
  `I4Base.PrimitiveSeeds.scalarForm,
  `I4Base.PrimitiveSeeds.scalarFunctionalTranscendental,
  `I4Base.SeedBox.jetsAt,
  `I4Base.SeedBox.jetsFunctional,
  `I4Base.SeedBox.jointRectangleAt,
  `I4Base.SeedBox.ordinaryFunctional,
  `I4Base.VectorData.criterion,
  `I4Base.VectorData.dropColumns,
  `I4Base.VectorData.kernel,
  `I4Base.VectorData.rank,
  `I4Base.blockSymbols,
  `I4Base.boxSize,
  `I4Base.edgeCard,
  `I4Base.pascalAtTwoThirds,
  `I4Base.pascalBoxes,
  `I4Base.thirdSpecializes,
  `I4Base.uniformClearedLiftingAtOpeningOrMark,
  `I4Base.varyingPolynomial,
  `I4Contacto.Angles.angleSupplyWithAbscissae,
  `I4Contacto.Angles.faceAngleSupply,
  `I4Contacto.Angles.faceAngleSupplyWithAbscissae,
  `I4Contacto.Angles.faceLocalAtPlace,
  `I4Contacto.Angles.packingEstimate,
  `I4Contacto.Angles.scoreSamplingPrinciple,
  `I4Contacto.Effective.chooseDegree,
  `I4Contacto.Effective.strictLocalAtPlace,
  `I4Contacto.PureA1.specializesOfTwoPrimeSupport,
  `I4Contacto.Run102.firstAtPlace,
  `I4Contacto.detectLast,
  `I4Contacto.firstGrlexMinorContact,
  `I4Contacto.fixedorderByGrlexMinors,
  `I4Contacto.grlexDifferenceMinors,
  `I4Contacto.grlexFirstMinors,
  `I4Contacto.poleCheck,
  `I4Contacto.positiveRowTest,
  `I4Contacto.secondGrlexMinorContact,
  `I4Contacto.shortMultiple,
  `I4Contacto.transfer51,
  `I4Descenso.IndependentRoutes.functionalDegree,
  `I4Descenso.Lambert.intBase,
  `I4Descenso.Parameters,
  `I4Descenso.PrintedRotation.independenceAtMarked,
  `I4Descenso.PrintedRotation.markedRankAndIdeal,
  `I4Descenso.PrintedRotation.markedTransport,
  `I4Descenso.PrintedRotation.rotclasses,
  `I4Descenso.PrintedRotation.rotclasses_apply,
  `I4Descenso.RationalBands.typedRank,
  `I4Descenso.Scalar.markOnePlace,
  `I4Descenso.carry,
  `I4Descenso.crtClear,
  `I4Descenso.detectionAtQ,
  `I4Descenso.filterAtQ,
  `I4Descenso.gradientFormula,
  `I4Descenso.oneCover,
  `I4Descenso.onestepAtQ,
  `I4Descenso.prefixEstimateAtContracting,
  `I4Descenso.printedWindow,
  `I4Descenso.schedule,
  `I4Dispersa.Boxes.Witness,
  `I4Dispersa.Boxes.eventualExact,
  `I4Dispersa.ContactFor,
  `I4Dispersa.PrintedRatio,
  `I4Dispersa.Scheme.eventualPrintedRatio,
  `I4Dispersa.actualContact,
  `I4Dispersa.basisAt,
  `I4Dispersa.contactAtScale,
  `I4R4Final.functional,
  `I6B.Elim.contact13B,
  `I6B.all_prime_monomials,
  `I6B.all_zeros,
  `I6B.article_I_B,
  `I6B.common_masks,
  `I6B.corollary_13_1,
  `I6B.corollary_1_1,
  `I6B.descent,
  `I6B.dil_shift,
  `I6B.finite_budget,
  `I6B.functional_B,
  `I6B.functional_K,
  `I6B.integral_basis,
  `I6B.monomials_all]

def names3 : List Name := [
  `I6B.normalize,
  `I6B.rotations,
  `I6B.simultaneous_period,
  `I6B.test13A,
  `I6bA2.atIntegerReciprocal,
  `I6bA2.atPisotReciprocal,
  `I6bA2.atPowerCondition,
  `I6bA2.atSalemReciprocal,
  `I6bA2.atSqrtTwoReciprocal,
  `II105.independentOfPivot,
  `II105.jetCoeffDiagonal,
  `II105.jetCoeffSupport,
  `II106.Data,
  `II106.bridge,
  `II106.cob,
  `II106.divA,
  `II106.sig,
  `II106.solves,
  `II106.tests,
  `II106.valAt,
  `II106.vertex,
  `II106.weight,
  `II107.converges,
  `II107.eventual,
  `II107.unique,
  `II107.valAtSummable,
  `II107.wittSubgroup,
  `II108.coefficients,
  `II109.height,
  `II118.lift,
  `II118.reducedShift,
  `II118.seriesLift,
  `II119.ker,
  `II119.onto,
  `II120.lemma31,
  `II121.add,
  `II121.reduced,
  `II121.row,
  `II121.shift,
  `II150.batchContact,
  `II150.returnOrder,
  `II150.step,
  `II153.countSites,
  `II155.Setup.fixed,
  `II155.setup,
  `II157.coherent,
  `II157.column,
  `II157.invertibleX,
  `II157.matchesJets,
  `II157.recover,
  `II157.testBranch,
  `II157.testW,
  `II157.testX,
  `II157.transfer,
  `II161.systemFinite,
  `II164.liftDensity,
  `II164.moore,
  `II166.coef,
  `II166.shape,
  `II169.generic,
  `II171.lemma36,
  `II172.prop25,
  `II174.Orbit.curve,
  `II174.fullK3,
  `II174.lemma22,
  `II174.printed21,
  `II175.Free,
  `II175.H1,
  `II175.H2,
  `II175.H3,
  `II175.Level,
  `II175.Pattern,
  `II175.Tower,
  `II175.cor29204,
  `II175.cyc,
  `II175.finiteCycles,
  `II175.h1,
  `II175.h2,
  `II175.h3,
  `II175.prop28,
  `II175.singleCycles,
  `II176.prop23,
  `II177.cor11204,
  `II177.cor12204,
  `II177.easyMany,
  `II177.easyOne,
  `II177.evaluated204,
  `II177.longPivot,
  `II177.specialize204,
  `II178.allowed,
  `II178.collision204,
  `II178.coordinates204,
  `II178.easy,
  `II178.numbers204,
  `II178.printedIdeal204,
  `II178.two,
  `II178.worked204,
  `II179.lemma33,
  `II180.criterion,
  `II183.cor51204,
  `II183.finiteLift204,
  `II184.scalarCase204,
  `II185.cor52204,
  `II187.separation,
  `II189.lemma311,
  `II190.lemma310,
  `II193.enough,
  `II193.prop41,
  `II194.excluded,
  `II195.finiteTest,
  `II198.example54,
  `II198.failure,
  `II204.cor204,
  `II204.finite204,
  `II204.main204,
  `II208.lemma43,
  `II211.lemma42,
  `II214.recover,
  `II216.example210,
  `II218.example26,
  `II218.tests24,
  `II218.tests26,
  `II221.remark56,
  `II221.strictFromWords,
  `II222.necessary,
  `II222.sufficient,
  `II226.loss,
  `II226.safe,
  `II228.theorem61,
  `II230.direct,
  `II230.valueOnly,
  `II241.generic,
  `II245.maps,
  `II245.positive,
  `II245.scalar,
  `II258.tests53,
  `II261.germs,
  `II261.values,
  `II263.rank,
  `II271.orbit,
  `InputB104.inputB,
  `MahlerII.Norm.bounded_index_dense,
  `Matveev.matveev_real,
  `Port103.euler,
  `Port103.measure,
  `Port103.ordinary,
  `Port103.sparse,
  `Port103.third,
  `StableI.Closed.commonPlace,
  `StableI.Closed.functionalVarying,
  `StableI.Closed.jointPure,
  `StableI.Closed.pascalCube,
  `StableI.Closed.pascalRectangle,
  `StableI.Closed.primitiveBandFiniteness,
  `StableI.Closed.sparseGap,
  `StableI.Closed.sparseOrder,
  `StableI.Closed.sparsePascalAtTwoThirds,
  `StableI.Closed.thirdVarying,
  `StableI.Face.det_ne_zero_of_dominance,
  `StableI.Face.elementaryRayMultipliers,
  `StableI.Face.faceAngleSupplyWithAbscissae,
  `StableI.Face.specializes,
  `StableII.cutHT,
  `StableII.cutHTReal,
  `StableII.projection]

def names : List Name := names0 ++ names1 ++ names2 ++ names3

/-- the library of a module, if it is one of the third-party proofs included in this project -/
def library (m : Name) : Option String :=
  match m.getRoot with
  | `P | `Q | `Statements => some "subspace theorem"
  | `Matveev => some "Matveev"
  | `OAI => some "OpenAI library"
  | _ => none

def used (c : ConstantInfo) : Array Name :=
  let t := c.type.getUsedConstants
  let t := match c.value? (allowOpaque := true) with | some v => t ++ v.getUsedConstants | none => t
  match c with
  | .inductInfo i => t ++ i.ctors.toArray
  | .ctorInfo i => t.push i.induct
  | .recInfo i => t ++ i.all.toArray
  | _ => t

elab "#coverage_audit" : command => do
  let env ← getEnv
  -- the closure of all cited names, with the reversed edges
  let mut todo : Array Name := names.toArray
  let mut seen : NameSet := {}
  let mut back : Std.HashMap Name (Array Name) := {}
  let mut seeds : Std.HashMap String (Array Name) := {}
  let mut axs : Array Name := #[]
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing constant {n}"
    if let some i := env.getModuleIdxFor? n then
      if let some l := library env.header.moduleNames[i.toNat]! then
        seeds := seeds.alter l fun a => some ((a.getD #[]).push n)
    if let .axiomInfo _ := c then
      axs := axs.push n
    for m in used c do
      back := back.alter m fun a => some ((a.getD #[]).push n)
      unless seen.contains m do todo := todo.push m
  -- everything that reaches a set of constants
  let above := fun (s : Array Name) => Id.run do
    let mut r : NameSet := {}
    let mut stack := s
    while h : 0 < stack.size do
      let n := stack[stack.size - 1]
      stack := stack.pop
      if r.contains n then continue
      r := r.insert n
      for m in back.getD n #[] do
        unless r.contains m do stack := stack.push m
    return r
  let libraries := (seeds.toArray.map fun (l, s) => (l, above s)).qsort fun a b => a.1 < b.1
  let axiomSets := (axs.qsort Name.lt).map fun a => (a, above #[a])
  for n in names do
    let some c := env.find? n | throwError "missing constant {n}"
    let kind := match c with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .inductInfo _ => "structure" | _ => "other"
    let as := axiomSets.filterMap fun (a, r) => if r.contains n then some a else none
    for a in as do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses the axiom {a}"
    let ls := libraries.filterMap fun (l, r) => if r.contains n then some l else none
    IO.println s!"COVERED {n} | {kind} | {", ".intercalate (as.toList.map toString)} | {if ls.isEmpty then "Mathlib only" else ", ".intercalate ls.toList}"
  IO.println s!"COVERED audit: {names.length} declarations, {seen.size} constants in the closure"

end CoverageAudit

#coverage_audit
