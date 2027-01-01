import ArticleOne.BArticle
import ArticleOne.BContact
import ArticleOne.BPeriod
import ArticleOne.Endpoints
import ArticleOne.I4BaseJetsR4
import ArticleOne.I4BaseMod
import ArticleOne.I4BasePrimitiveScalar
import ArticleOne.I4BasePrimitiveSeeds
import ArticleOne.I4BaseSaving
import ArticleOne.I4ContactoFixedOrderByGrlex
import ArticleOne.I4DescensoPrefix
import ArticleOne.I4DescensoPrintedRotClasses
import ArticleOne.I4DescensoRationalBands
import ArticleOne.I6bA2Examples
import ArticleOne.I6bA2Marked
import ArticleOne.Subspace103
import CandidateI.BridgeFixed
import CandidateI.BridgeOrbit
import CandidateI.Directions
import CandidateI.Enlarge
import CandidateI.EquivCL
import CandidateI.Examples
import CandidateI.FacePrinted
import CandidateI.Forms
import CandidateI.GridConvex
import CandidateI.GridFunctions
import CandidateI.Inclusion
import CandidateI.MovedPoints
import CandidateI.MovedPointsComplex
import CandidateI.MovedPointsRoots
import CandidateI.Nested
import CandidateI.OnePlaceFinite
import CandidateI.Opening.Divisors
import CandidateI.Opening.Grid
import CandidateI.Opening.Ordered
import CandidateI.Opening.PascalPlaces
import CandidateI.Opening.ScalarRank
import CandidateI.Orbits
import CandidateI.Orbits.Criterion
import CandidateI.Orbits.MarkedBound
import CandidateI.Orbits.MovedJoint
import CandidateI.Orbits.MovedTwoAdic
import CandidateI.Orbits.MovedValues
import CandidateI.Orbits.RotDiffSeveral
import CandidateI.Orbits.SingleOrbit
import CandidateI.Orbits.SmallWeights
import CandidateI.Petridis
import CandidateI.PlaceCompositions
import CandidateI.Places
import CandidateI.Printed.Angles
import CandidateI.Printed.Area
import CandidateI.Printed.Carry
import CandidateI.Printed.Classes
import CandidateI.Printed.CoprimeBases
import CandidateI.Printed.Descent
import CandidateI.Printed.EdgeRay
import CandidateI.Printed.Elimination
import CandidateI.Printed.ExampleMonoid
import CandidateI.Printed.FirstPowersPrinted
import CandidateI.Printed.FourConditionsChain
import CandidateI.Printed.JetsPrinted
import CandidateI.Printed.Mark
import CandidateI.Printed.Partition
import CandidateI.Printed.PoleTest
import CandidateI.Printed.RayMinors
import CandidateI.Printed.RectangleFunctions
import CandidateI.Printed.Rotation
import CandidateI.Printed.RotationInvariants
import CandidateI.Printed.Score
import CandidateI.Printed.Seeds
import CandidateI.Printed.ShortMultiples
import CandidateI.Printed.SparseOutside
import CandidateI.Printed.Subspaces
import CandidateI.Printed.TwistExample
import CandidateI.RotDiff
import CandidateI.Scales
import CandidateI.Sections.CompositeBase
import CandidateI.Sections.ContactPrintedInputs
import CandidateI.Sections.InfiniteTrace
import CandidateI.Sections.InfiniteTraceInputs
import CandidateI.Sections.MahlerForm
import CandidateI.Sections.PacketTransferField
import CandidateI.Sections.ShortRelations
import CandidateI.Sections.ShortRelationsInputs
import CandidateI.Sections.ShortRelationsProvider
import CandidateI.Sections.ThreePrime
import CandidateI.Sections.ThreePrimeMore
import CandidateI.SparsePlaceRank
import CandidateI.Thin.ArithGap
import CandidateI.Thin.ConsEuler
import CandidateI.Thin.ConsExample
import CandidateI.Thin.ConsInv
import CandidateI.Thin.ConsMain
import CandidateI.Thin.ConsPrinted
import CandidateI.Thin.Families
import CandidateI.Thin.FinalMain
import CandidateI.Thin.Invariance
import CandidateI.Thin.PhasesFam
import CandidateI.Thin.TraceTest
import CandidateI.Trace.Attained
import CandidateI.Trace.OneStep
import CandidateI.Trace.PacketLemma
import CandidateI.Trace.PrintedFamilies
import CandidateI.Trace.RankList
import CandidateI.Trace.Recognize
import CandidateI.Trace.Slopes
import CandidateI.Trace.ThreeBases
import CandidateI.Trace.TransferField
import CandidateI.ValuePlaceMain
import CandidateI.Values.ConjectureBound
import CandidateI.Values.Contracting
import CandidateI.Values.Density
import CandidateI.Values.OneBase
import CandidateI.Weights.JointSeeds
import CandidateI.Weights.ParameterDerivatives
import CandidateI.Weights.Rotations
import CandidateI.Width
import CandidateI.ZeroSlope
import Common.Degree
import Exact.Divisibility
import StableI.Closures

/-!
# Article I: the other results that are proved as printed

One public name for each numbered statement (or part of one) beyond the principal theorems of `MahlerEquations/ArticleI/Main.lean`.
`#check` shows the statement and `#print` its source. The number and the label of the article are in the comment. `COVERAGE.md`
compares each statement with the printed one and lists the results that are proved in part or not at all.
-/

set_option autoImplicit false

namespace MahlerEquations.ArticleI

/-! ### Section 1 -/

/-- **Text, p. 2** (`Conjecture C`): the inequality in Conjecture C. -/
alias rank_upper_bound := CandidateI.Values.rank_le

/-- **Text, p. 2** (`Conjecture C`): the same at every contracting place. -/
alias rank_upper_bound_at_place := CandidateI.Values.rank_le_at_place

/-- **Text, p. 2** (`Conjecture C`): Conjecture C holds exactly when the values of every basis of classes are independent. -/
alias conjectureC_iff_independent_basis := CandidateI.Values.conjectureC_iff_independent

/-- **Text, p. 2** (`Section 1`): any two of G(a), G(a^2), G(a^3) are independent and every relation follows from the equation, at every contracting place. -/
alias opening_values := CandidateI.Opening.values_at_place

/-- **Text, p. 2** (`Section 1`): the 2-adic case, at 2/3 and at 2. -/
alias opening_values_two_adic := CandidateI.Opening.opening_two_adic

/-- **Text, p. 6** (`Section 1`): ordered factorizations for distinct sets of primes. -/
alias ordered_factorizations := CandidateI.Opening.ordered_independent

/-- **Text, p. 6** (`Section 1`): the divisor series. -/
alias divisor_series := CandidateI.Opening.opening_divisors

/-- **Text, p. 4** (`Section 1`): the grid of iterates: a transcendence basis, and the degree with the first two derivatives. -/
alias opening_grid := CandidateI.Opening.opening_grid

/-- **Text, p. 6** (`Section 1`): the limiting support is the whole simplex. -/
alias ordered_factorizations_support := CandidateI.Opening.ordered_limiting

/-! ### Theorem A and Section 2 -/

/-- **Theorem A** (`toc:rank`): case (1), two exponent directions, in the given complex embedding. -/
alias rank_preservation_two_directions := CandidateI.A1.complexVarying

/-- **Theorem A** (`toc:rank`): case (1) at every contracting place. -/
alias rank_preservation_two_directions_at_place := CandidateI.A1.atPlaceVarying

/-- **Theorem A** (`toc:rank`): case (2), the Pisot-Salem condition. -/
alias rank_preservation_pisot_salem := I6bA2.atPowerCondition

/-- **Theorem A** (`toc:rank`): case (3), polynomial right-hand sides, in the given complex embedding. -/
alias rank_preservation_polynomial := StableI.Closed.thirdVarying

/-- **Theorem A** (`toc:rank`): case (3) at every contracting place. -/
alias rank_preservation_polynomial_at_place := CandidateI.SparsePlace.thirdAtPlaceVarying

/-- **Theorem A** (`toc:rank`): the points 1/b. -/
alias pisot_salem_integer_reciprocal := I6bA2.atIntegerReciprocal

/-- **Theorem A** (`toc:rank`): the point 1/√2. -/
alias pisot_salem_sqrt_two := I6bA2.atSqrtTwoReciprocal

/-- **Corollary 2.3** (`scalar`): values of one solution, two exponent directions, every contracting place. -/
alias scalar_values_at_place := CandidateI.Places.scalarAtPlace

/-- **Corollary 2.3** (`scalar`): when the solution is rational. -/
alias scalar_rational_iff := ArticleI.scalarRational

/-- **Corollary 2.3** (`scalar`): otherwise it is transcendental over K(z). -/
alias scalar_functional_transcendental := I4Base.PrimitiveSeeds.scalarFunctionalTranscendental

/-- **Lemma 2.4** (`affine`): affine elimination. -/
alias affine_elimination := AffineElimination.affine_elimination

/-- **Corollary 2.5** (`liftdegree`): lifting relations without increasing the degree, in the cases of the article. -/
alias lifting_without_degree_increase := CandidateI.Thin.Cons.liftdegree_cases

/-- **Corollary 2.6** (`homlift`): homogeneous lifting, in the cases of the article. -/
alias homogeneous_lifting := CandidateI.Thin.Cons.homlift_cases

/-- **Corollary 2.7** (`jetcor`): Euler derivatives at a point with (PS). -/
alias euler_derivatives_rank_and_ideal := I4Base.Operators.eulerRankIdeal

/-- **Corollary 2.7** (`jetcor`): ordinary derivatives at a point with (PS). -/
alias ordinary_derivatives_rank := I4Base.Operators.ordinaryRankGenerators

/-- **Theorem 2.8** (`face`): the two-prime face criterion in the notation of the section. -/
alias face_criterion := CandidateI.FacePrinted.face_printed

/-- **Remark 2.2** (`singleplace`): the condition of Theorem 2.1(b) with exponent one holds exactly when the given complex place is the only contracting place of the field of the point. -/
alias further_places_criterion := CandidateI.Printed.singleplace

/-- **Remark 2.2** (`singleplace`): otherwise another place contracts the point. -/
alias further_places := CandidateI.Printed.singleplace_further

/-- **Remark 2.9** (`coprimei`): rank, ideal and lower bound at every place. -/
alias coprime_bases_values := CandidateI.Printed.coprime_bases

/-- **Remark 2.9** (`coprimei`): the same at the given complex place. -/
alias coprime_bases_values_complex := CandidateI.Printed.coprime_bases_complex

/-- **Remark 2.2** (`singleplace`): the condition (PS) holds for some exponent exactly when no finite place contracts the point and every contracted conjugate is a root of unity times the point or its complex conjugate. -/
alias pisot_salem_test := CandidateI.Printed.mark_test

/-! ### Section 3 -/

/-- **Lemma 3.1** (`seed`): uniqueness of the seed expansion. -/
alias seed_expansion_unique := I4Base.PrimitiveSeeds.action_injective

/-- **Lemma 3.3** (`ev`): minimal sums; through the imported subspace theorem. -/
alias minimal_sums := Check103.minimal

/-- **Lemma 3.1** (`seed`): which series have a seed expansion. -/
alias seed_expansion_criterion := CandidateI.Printed.seed_criterion

/-- **Lemma 3.1** (`seed`): existence of the expansion. -/
alias seed_expansion_exists := CandidateI.Printed.seed_existence

/-- **Lemma 3.2** (`ratcriterion`): when a symbol gives a rational function. -/
alias rational_operator_criterion := CandidateI.Printed.ratcriterion

/-- **Lemma 3.1** (`seed`): the seed lemma, complete. -/
alias seed_lemma := CandidateI.Printed.seed_lemma

/-! ### Section 4 -/

/-- **Lemma 4.1** (`gaplemma`): first assertion, archimedean places. -/
alias taylor_gap := CandidateI.Thin.Arith.gaplemma_one

/-- **Lemma 4.1** (`gaplemma`): first assertion, finite places. -/
alias taylor_gap_ultrametric := CandidateI.Thin.Arith.gaplemma_one_ultra

/-- **Lemma 4.1** (`gaplemma`): second assertion. -/
alias product_formula_gap := CandidateI.Thin.Arith.gaplemma_two

/-! ### Section 5 -/

/-- **Theorem 5.1** (`fixedorder`): the order of contact of a fixed list. -/
alias order_of_contact := I4Contacto.fixedorderByGrlexMinors

/-- **Proposition 5.2** (`fixedspace`): the subspace fixed by the rotations. -/
alias order_of_contact_fixed_space := CandidateI.BridgeFixed.fixedspace_printed

/-- **Lemma 5.6** (`onestepfixed`): one elimination step at slope zero. -/
alias one_elimination_step_zero_slope := CandidateI.ZeroSlope.zeroSlope

/-- **Lemma 5.5** (`incrementtests`): tests on increments for the slope. -/
alias increment_tests := CandidateI.Trace.Slopes.increments

/-- **Lemma 5.6** (`onestepfixed`): one elimination step, for every slope. -/
alias one_elimination_step := CandidateI.Trace.OneStep.one_step

/-- **Lemma 5.7** (`stab`): a descending family of finite unions of subspaces is eventually constant. -/
alias unions_of_subspaces_stabilize := CandidateI.Printed.Unions.unions_stabilize

/-- **Lemma 5.7** (`stab`): the irredundant decomposition is unique. -/
alias unions_of_subspaces_unique := CandidateI.Printed.Unions.unique_irredundant

/-- **Lemma 5.8** (`rotcopies`): independence of rotated copies. -/
alias rotated_copies := CandidateI.Printed.Invariants.rotated_copies_inside

/-- **Lemma 5.9** (`simelim`): elimination with both degree bounds. -/
alias simultaneous_elimination := CandidateI.Printed.Elimination.simultaneous_elimination

/-- **Lemma 5.10** (`rotatedelim`): elimination after a rotation. -/
alias elimination_after_rotation := CandidateI.Printed.Elimination.elimination_after_rotation

/-- **Lemma 5.3** (`edgedetection`): detection of an edge along a ray. -/
alias edge_detection := CandidateI.Printed.edge_detection

/-- **Lemma 5.4** (`polecheck`): the test for poles. -/
alias pole_check := CandidateI.Printed.pole_check

/-! ### Section 6 -/

/-- **Text, p. 33** (`Section 6`): one pair (d, J) with enough density gives independence. -/
alias independence_from_density := CandidateI.Values.independent_of_pairs

/-- **Lemma 6.2** (`transfer`): from forms to polynomials, for every number field containing the data and every scale between M^2 and exp(AM). -/
alias transfer_to_polynomials := CandidateI.Trace.TransferField.transfer

/-- **Remark 6.4** (`covercost`): a partition of the irreducible factors gives a cover. -/
alias partition_of_denominator := CandidateI.Printed.partition_cover

/-- **Remark 6.4** (`covercost`): the conclusion for values. -/
alias partition_of_denominator_values := CandidateI.Printed.partition_values

/-- **Lemma 6.1** (`shortmultiple`): short multiples of a denominator. -/
alias short_multiples := CandidateI.Printed.short_multiples

/-! ### Section 7 -/

/-- **Lemma 7.1** (`score`): the score. -/
alias score_bound := CandidateI.Printed.score

/-- **Lemma 7.2** (`area`): the area. -/
alias area_bound := CandidateI.Printed.area_printed

/-- **Lemma 7.3** (`anglestage`): the stage of angles. -/
alias angle_stage := CandidateI.Printed.anglestage

/-- **Lemma 7.4** (`rayminors`): minors along the rays. -/
alias ray_minors := CandidateI.Printed.ray_minors

/-! ### Section 8 -/

/-- **Corollary 8.3** (`twodirections`): Corollary 8.3, a common denominator in two directions. -/
alias two_exponent_directions := CandidateI.Forms.twodirections

/-- **Lemma 8.4** (`width`): width of a product. -/
alias width_mul := CandidateI.Width.width_mul

/-- **Lemma 8.4** (`width`): exponent span of a divisor. -/
alias exponent_span_of_dvd := CandidateI.Width.mem_diffSpan_of_dvd

/-- **Proposition 8.5** (`diffspan`): the support of the reduced denominator lies in L(P_1)+...+L(P_t). -/
alias exponent_span_of_solution := CandidateI.Inclusion.diffspan

/-- **Proposition 8.6** (`twoforms`): (i) iff (ii). -/
alias dim_iff_lcm := CandidateI.Forms.span_lcm

/-- **Proposition 8.6** (`twoforms`): (i) iff (iii). -/
alias dim_iff_two_base_operator := CandidateI.Enlarge.iff_operator_printed

/-- **Proposition 8.6** (`twoforms`): (iv) implies (i). -/
alias dim_iff_equations := CandidateI.Inclusion.dim_of_equations

/-- **Remark 8.8** (`twobases`): the product operator of the example. -/
alias two_base_operator_example := CandidateI.Examples.twobases_product

/-- **Remark 8.8** (`twobases`): no equation with two dilations. -/
alias not_two_dilations := CandidateI.Examples.not_two_dilations

/-- **Remark 8.8** (`twobases`): the three exponent vectors are the indecomposable elements. -/
alias indecomposable_exponents := CandidateI.Printed.Twists.indecomposable_iff

/-- **Remark 8.8** (`twobases`): the product of the twists. -/
alias twisted_products := CandidateI.Printed.Twists.twist_product_example

/-- **Remark 8.7** (`fourconditions`): the implications between the four conditions. -/
alias four_conditions := CandidateI.Printed.FourConditions.chain

/-! ### Section 9 -/

/-- **Lemma 9.1** (`thininv`): limiting support of a sum of spaces. -/
alias limiting_support_sup := CandidateI.Thin.Fam.lam_sup

/-- **Lemma 9.1** (`thininv`): the limiting support depends on the classes only. -/
alias limiting_support_of_classes := CandidateI.Thin.Cons.limitingSupport_eq_of_printed

/-- **Theorem 9.2** (`thin`): Theorem 9.2 (a) and (c). -/
alias finite_trace_ac := CandidateI.Thin.Final.thin_ac_proved

/-- **Proposition 9.3** (`thintest`): Proposition 9.3 (b), (iii) implies (i). -/
alias trace_finite_of_rays := CandidateI.Thin.TraceTest.trace_finite

/-- **Proposition 9.3** (`thintest`): the sufficient condition after Proposition 9.3. -/
alias trace_finite_of_restriction := CandidateI.Thin.TraceTest.trace_finite_of_restriction

/-- **Corollary 9.5** (`steps`): Corollary 9.5 (a) and (c). -/
alias several_bases := CandidateI.Thin.Cons.steps_printed_euler

/-- **Corollary 9.5** (`steps`): the bases 6, 10, 15. -/
alias example_six_ten_fifteen := CandidateI.Thin.Cons.example_6_10_15_N

/-- **Lemma 9.6** (`thinfam`): Lemma 9.6, the choice. -/
alias families_of_regions := CandidateI.Thin.Fam.famChoice_exists

/-- **Lemma 9.8** (`thinphase`): Lemma 9.8. -/
alias simultaneous_phases := CandidateI.Thin.phases

/-- **Lemma 9.11** (`thinpet`): Lemma 9.11. -/
alias linear_pluennecke := CandidateI.Petridis.iterate_le

/-- **Lemma 9.11** (`thinpet`): its consequence. -/
alias linear_pluennecke_lower := CandidateI.Petridis.lower_bound

/-- **Lemma 9.14** (`thintiming`): Lemma 9.14 (i) for m ≥ 2. -/
alias nested_scales := CandidateI.Scales.timing

/-- **Lemma 9.14** (`thintiming`): Lemma 9.14 (ii). -/
alias nested_scales_persist := CandidateI.Nested.persist

/-- **Proposition 9.3** (`thintest`): the bound on the components, the equivalence of the three conditions and the vectors of the isolated points. -/
alias trace_recognition := CandidateI.Trace.Recognize.recognize

/-- **Lemma 9.6** (`thinfam`): the families with the choice made in the text. -/
alias families_of_regions_printed := CandidateI.Trace.PrintedFamilies.families

/-- **Lemma 9.9** (`thinpack`): packets of sums, with the fourth moment. -/
alias packet_lemma := CandidateI.Trace.PacketLemma.packet_lemma

/-- **Proposition 9.12** (`thinrank`): the two rank inequalities for an adapted list. -/
alias rank_of_list := CandidateI.Trace.RankList.rank_list

/-- **Remark 9.4** (`thinscope`): the bases 6, 10, 15: no earlier criterion applies. -/
alias three_bases := CandidateI.Trace.ThreeBases.three_bases_criteria

/-- **Remark 9.4** (`thinscope`): the same for every set of three or more primes. -/
alias products_of_all_but_one_prime := CandidateI.Trace.ThreeBases.products_but_one

/-- **Lemma 9.10** (`thincomp`): compression of an adapted list. -/
alias compression_list := CandidateI.Trace.RankList.compression_list

/-- **Proposition 9.3** (`thintest`): the bound on the components is attained. -/
alias trace_bound_attained := CandidateI.Trace.Attained.attained

/-- **Lemma 9.13** (`thintransfer`): specialization from packets, for every choice in the table of choices. -/
alias specialization_from_packets := CandidateI.Sections.lemma_9_13_field

/-- **Remark 9.15** (`thineff`): Theorem 9.2 with Lemma 9.7 as its only hypothesis. -/
alias trace_theorem_from_short_relations := CandidateI.Sections.theorem_9_2_of_noRelations

/-- **Lemma 9.7** (`thinnr`): no short relations. -/
alias short_relations := CandidateI.Sections.lemma_9_7_closed

/-- **Lemma 9.7** (`thinnr`): the same over input (a), a hypothesis. -/
alias short_relations_of_evertse := CandidateI.Sections.lemma_9_7

/-! ### Sections 10 to 13 -/

/-- **Lemma 10.2** (`rationalband`): rational operators satisfy the strong band condition. -/
alias rational_operators_band := I4Descenso.RationalBands.typedRank

/-- **Lemma 10.3** (`prefixlemma`): prefix estimate at the contracting places. -/
alias prefix_estimate := I4Descenso.prefixEstimateAtContracting

/-! ### Section 11 -/

/-- **Lemma 11.1** (`carry`): valuations of sums of active boxes. -/
alias tied_valuations := CandidateI.Printed.tied_valuations

/-- **Lemma 11.1** (`carry`): which boxes can be active, for all large Q. -/
alias active_boxes := CandidateI.Printed.carry_active

/-- **Lemma 11.1** (`carry`): no sum of active boxes is a multiple of Q, for all large Q. -/
alias no_multiple := CandidateI.Printed.carry_no_multiple

/-- **Lemma 11.2** (`signedlemma`): coefficients in the window. -/
alias coefficient_window := CandidateI.Printed.Descent.signed_lemma

/-! ### Section 12 -/

/-- **Lemma 12.1** (`detectrow`): a centre that lowers the degree. -/
alias leading_term_detected := CandidateI.Printed.Descent.detect_row

/-! ### Section 13 -/

/-- **Lemma 13.2** (`rotclasses`): rotation of classes. -/
alias rotation_of_classes := I4Descenso.PrintedRotation.rotclasses_apply

/-- **Text, p. 79** (`After Theorem 13.4`): the dimension over the rational numbers of the values at 1/b. -/
alias linear_rank_at_rational_points := CandidateI.Opening.scalar_linear_rank

/-- **Lemma 13.1** (`onestep`): one step of the descent, at every allowed centre. -/
alias one_descent_step := CandidateI.Printed.Descent.every_step

/-- **Corollary 13.3** (`markedbound`): lower bound at a point satisfying (PS). -/
alias lower_bound_of_pisot_salem := CandidateI.Orbits.MarkedBound.markedbound

/-! ### Section 14 -/

/-- **Theorem 14.1** (`sp:t`): the lower bound of Theorem 14.1. -/
alias polynomial_seed_measure := Port103.measure

/-- **Lemma 14.2** (`sp:mod`): moduli with small group exponent. -/
alias small_exponent_moduli := I4Base.Moduli.spMod

/-- **Lemma 14.2** (`sp:mod`): number of residues. -/
alias small_exponent_residues := I4Base.Moduli.residues

/-- **Lemma 14.3** (`sp:contact`): contact at sparse scales, for every independent family of sections. -/
alias sparse_contact_printed := CandidateI.Sections.lemma_14_3

/-- **Lemma 14.3** (`sp:contact`): the same with the bound for linear forms in logarithms as a hypothesis. -/
alias sparse_contact_from_logarithms := CandidateI.Sections.lemma_14_3_of_logarithmBound

/-! ### Section 15 -/

/-- **Corollary 15.1** (`coprimebases`): pairwise coprime bases. -/
alias pairwise_coprime_bases := I6B.corollary_13_1

/-- **Lemma 15.2** (`valperiod`): periodicity test. -/
alias periodicity_test := I6B.test13A

/-- **Lemma 15.3** (`valcontact`): uniform contact. -/
alias uniform_contact := I6B.Elim.contact13B

/-- **Corollary 15.4** (`valfinite`): Theorem B at every contracting place. -/
alias valuation_weights_finite_place := CandidateI.ValuePlace.corollary_15_4

/-- **Text, p. 92** (`Section 15`): the weight min(nu_2, nu_3) nu_5 nu_7 does not have the form (W) for any finite set of primes. -/
alias composite_base := CandidateI.Sections.composite_not_prime

/-! ### Section 16 -/

/-- **Proposition 16.1** (`grid:convex`): convex regions and omitted columns, values. -/
alias convex_regions := CandidateI.GridConvex.grid_convex

/-- **Proposition 16.1** (`grid:convex`): the same for functions. -/
alias convex_regions_functions := CandidateI.GridConvex.grid_convex_functions

/-- **Corollary 16.2** (`firstpowers`): the first N powers, polynomial inputs. -/
alias first_powers_polynomial_seed := CandidateI.PlaceCompositions.firstpowers_iota

/-- **Corollary 16.2** (`firstpowers`): the first N powers under Theorem 9.2. -/
alias first_powers_finite_trace := CandidateI.Thin.Cons.firstpowers_thin_case

/-- **Corollary 16.4** (`rectangle`): boundary of a rectangle, functions. -/
alias rectangle_functions := CandidateI.Printed.rectangle_functions

/-- **Corollary 16.4** (`rectangle`): boundary of a rectangle, at most two primes. -/
alias rectangle_values := CandidateI.PlaceCompositions.rectangle_small

/-- **Proposition 16.5** (`orbitcriterion`): orbit criterion, the relation. -/
alias orbit_relation := CandidateI.Orbits.orbit_iff_monoid

/-- **Proposition 16.5** (`orbitcriterion`): orbit criterion, converse. -/
alias orbit_converse := CandidateI.BridgeOrbit.orbit_converse_monoid

/-- **Lemma 16.7** (`rotdiff`): rotated differences, part 1. -/
alias rotated_differences := CandidateI.RotDiff.rotdiff

/-- **Corollary 16.8** (`movedpoints`): points moved by a local automorphism, part 1. -/
alias moved_points_one := CandidateI.MovedPoints.movedpoints_one_printed

/-- **Corollary 16.8** (`movedpoints`): part 3. -/
alias moved_points_complex := CandidateI.MovedPoints.movedpoints_three

/-- **Corollary 16.8** (`movedpoints`): part 4. -/
alias moved_points_opposite := CandidateI.MovedPoints.movedpoints_four

/-- **Remark 16.6** (`one`): one-base equations for a composite list. -/
alias one_base := CandidateI.Values.mahlerEquation_iff

/-- **Remark 16.6** (`one`): the function G satisfies no equation in one base. -/
alias one_base_pascal := CandidateI.Values.pascal_no_equation

/-- **Corollary 16.2** (`firstpowers`): values under (PS). -/
alias first_powers_pisot_salem := CandidateI.Printed.FirstPowers.first_powers_marked

/-- **Corollary 16.2** (`firstpowers`): two exponent directions, at every contracting place. -/
alias first_powers_two_directions := CandidateI.Printed.FirstPowers.first_powers_two

/-- **Corollary 16.2** (`firstpowers`): polynomial right-hand sides, at every contracting place. -/
alias first_powers_polynomial := CandidateI.Printed.FirstPowers.first_powers_only_iota

/-- **Corollary 16.2** (`firstpowers`): finite trace, at every contracting place. -/
alias first_powers_trace := CandidateI.Printed.FirstPowers.first_powers_finite_trace

/-- **Corollary 16.2** (`firstpowers`): the functions. -/
alias first_powers_functions := CandidateI.Printed.FirstPowers.first_powers_of_z

/-- **Corollary 16.2** (`firstpowers`): derivatives through a fixed order, under (PS). -/
alias first_powers_derivatives_pisot_salem := CandidateI.Printed.FirstPowers.jets_marked

/-- **Corollary 16.2** (`firstpowers`): derivatives, two exponent directions. -/
alias first_powers_derivatives_two_directions := CandidateI.Printed.FirstPowers.jets_two

/-- **Corollary 16.2** (`firstpowers`): derivatives, finite trace. -/
alias first_powers_derivatives_trace := CandidateI.Printed.FirstPowers.jets_finite_trace

/-- **Corollary 16.2** (`firstpowers`): derivatives, the functions. -/
alias first_powers_derivatives_functions := CandidateI.Printed.FirstPowers.jets_of_z

/-- **Lemma 16.3** (`privfactors`): private factors. -/
alias private_factors := CandidateI.Printed.privfactors

/-- **Lemma 16.3** (`privfactors`): pairwise coprime denominators. -/
alias pairwise_coprime_classes := CandidateI.Printed.coprime_independent

/-- **Corollary 16.10** (`valrotations`): weights given by polynomials times periodic functions. -/
alias periodic_weights := CandidateI.Weights.corollary_16_10

/-- **Corollary 16.10** (`valrotations`): the same at every contracting place. -/
alias periodic_weights_at_place := CandidateI.Weights.corollary_16_10_place

/-- **Corollary 16.11** (`app:weightder`): derivatives in the parameters. -/
alias parameter_derivatives := CandidateI.Weights.corollary_16_11

/-- **Corollary 16.12** (`jointseeds`): several seeds and their parameter derivatives. -/
alias joint_seeds := CandidateI.Weights.corollary_16_12

/-- **Proposition 16.5** (`orbitcriterion`): the two alternatives, for Euler and ordinary derivatives. -/
alias orbit_criterion := CandidateI.Orbits.Criterion.orbitcriterion

/-- **Lemma 16.7** (`rotdiff`): several roots of unity. -/
alias rotated_differences_several := CandidateI.Orbits.RotDiff.rotdiff_two

/-- **Corollary 16.8** (`movedpoints`): the 2-adic assertion. -/
alias moved_points_two_adic := CandidateI.Orbits.MovedTwoAdic.movedpoints_two

/-- **Corollary 16.8** (`movedpoints`): absolute convergence of the values. -/
alias moved_points_convergence := CandidateI.Orbits.MovedValues.combination_absolute

/-- **Corollary 16.9** (`movedjoint`): joint values, first assertion. -/
alias moved_points_joint := CandidateI.Orbits.MovedJoint.movedjoint

/-- **Corollary 16.9** (`movedjoint`): joint values, second assertion. -/
alias moved_points_joint_two_adic := CandidateI.Orbits.MovedTwoAdic.movedjoint_two

/-! ### Section 17 -/

/-- **Proposition 17.1** (`equivCL`): rank preservation is equivalent to lifting. -/
alias rank_iff_lifting := CandidateI.EquivCL.proposition_17_1

/-- **Corollary 17.3** (`singleorbit`): first assertion. -/
alias common_place_any_field := CandidateI.OnePlace.onePlace_printed

/-- **Text, p. 105** (`After Corollary 17.3`): 3/2 contracts only at 3. -/
alias three_halves_contracts := CandidateI.Values.threeHalves_contracts

/-- **Text, p. 105** (`After Corollary 17.3`): 2/3 contracts exactly at the real and the 2-adic places. -/
alias two_thirds_contracts := CandidateI.Values.twoThirds_contracts

/-- **Proposition 17.2** (`bandfailure`): independent functions whose values at 1/b are x, y, xy. -/
alias small_weights := CandidateI.Orbits.SmallWeights.bandfailure

/-- **Text, p. 103** (`Conjectures C and L`): the class of series in the form of one-base equations. -/
alias mahler_form := CandidateI.Sections.mahler_form

/-- **Text, p. 103** (`Conjectures C and L`): Conjecture L for constant weights and poles at roots of unity is equivalent to Conjecture C. -/
alias conjectureL_iff_conjectureC := CandidateI.Sections.conjectureL_iff_conjectureC

/-- **Text, p. 105** (`A three-prime family`): the displayed assertions. -/
alias three_prime_family := CandidateI.Sections.three_prime_family

/-- **Text, p. 105** (`A three-prime family`): reduced denominators and the area of the triangle. -/
alias three_prime_area := CandidateI.Sections.three_relative_area

/-- **Text, p. 107** (`Case (5)`): an infinite trace has positive dimension. -/
alias infinite_trace := CandidateI.Sections.infinite_trace

/-- **Proposition 17.2** (`bandfailure`): the functions lie outside the class of Theorem 2.1. -/
alias small_weights_outside := CandidateI.Printed.SparseBands.bandfailure_outside

/-- **Corollary 17.3** (`singleorbit`): the second assertion. -/
alias transfer_along_orbit := CandidateI.Orbits.SingleOrbit.singleorbit_transfer

/-- **Text, p. 107** (`Case (5)`): the open case (5) would give Conjecture C, with Evertse's theorem as a hypothesis. -/
alias conjectureC_of_extension_of_evertse := CandidateI.Sections.conjectureC_of_extension_of_evertse

end MahlerEquations.ArticleI
