import AppendixA.Compare.Statement
import AppendixA.HilbertLower.Lower
import AppendixA.HilbertUpper.Upper
import CandidateII.Bridge.Corollaries
import CandidateII.Bridge.HolomorphicExists
import CandidateII.Bridge.HolomorphicMain
import CandidateII.Bridge.LocNonzero
import CandidateII.Bridge.ParameterTaylor
import CandidateII.Bridge.Words
import CandidateII.Joint.CompositeLabels
import CandidateII.Joint.FiniteDependence
import CandidateII.Joint.LetterPerLabel
import CandidateII.Joint.LongMain
import CandidateII.Joint.OrbitsAndFailures
import CandidateII.Joint.PrintedJoint
import CandidateII.Joint.PrintedLocal
import CandidateII.Joint.ThirdEquationValues
import CandidateII.Local.BoundedIndex
import CandidateII.Local.Criterion
import CandidateII.Local.EachBlock
import CandidateII.Local.ExampleClauses
import CandidateII.Local.MooreAutomorphism
import CandidateII.Local.ResidualMatrix
import CandidateII.Local.ResidualTests
import CandidateII.Local.Rigidity
import CandidateII.Local.SizeEachBlock
import CandidateII.Local.Words
import CandidateII.Mixed.ConstLevels
import CandidateII.Mixed.Constants56
import CandidateII.Mixed.Integrality
import CandidateII.Mixed.Main56
import CandidateII.Opening.Solution
import CandidateII.Opening.Worked
import CandidateII.Zeros.Centres
import CandidateII.Zeros.LossSeries
import CandidateII.Zeros.Opening
import CandidateII.Zeros.Stopping
import CandidateII.Zeros.UniformDepth
import Common.Degree
import Core.Apps187
import Core.Apps204
import Core.Clearing208
import Core.Cycle175
import Core.Degree218
import Core.Depth228
import Core.Dichotomy271
import Core.Direct230
import Core.Example216
import Core.Example218
import Core.Independent261
import Core.Nodes120
import Core.Nonperiod218
import Core.Printed174
import Core.Return172
import Core.Return175
import Core.Return176
import Core.Return222
import Core.Scale211
import Core.Soluble218
import Core.Total226
import Core.Tri121
import Core.WittConcrete
import StableII.Cut
import StableII.Projection

/-!
# Article II: the other results that are proved as printed

One public name for each numbered statement (or part of one) beyond the principal theorems of `MahlerEquations/ArticleII/Main.lean`.
`#check` shows the statement and `#print` its source. The number and the label of the article are in the comment. `COVERAGE.md`
compares each statement with the printed one and lists the results that are proved in part or not at all.
-/

set_option autoImplicit false

namespace MahlerEquations.ArticleII

/-! ### Section 1 -/

/-- **Corollary 1.1** (`ex:universal`): the values of the derivatives `θ^j U`, as printed, for the power series solution. -/
alias universal_example_euler_derivatives := CandidateII.Bridge.cor11_euler

/-- **Corollary 1.2** (`ext:example`): the same for the family `G_{c,e}`, with `θ^j`. -/
alias weighted_example_euler_derivatives := CandidateII.Bridge.cor12_euler

/-- **Text, p. 2** (`main:zerotest`): the test is finite, with an explicit bound for k. -/
alias zero_test_finite := CandidateII.Zeros.zero_test_finite

/-- **Text, p. 2** (`main:zerotest`): the solution exists. -/
alias zero_test_solution := CandidateII.Zeros.exists_solution

/-- **Text, p. 2** (`main:zerotest`): the solution is unique among holomorphic functions. -/
alias zero_test_solution_unique := CandidateII.Zeros.solution_unique

/-- **Text, p. 2** (`main:zerotest`): Theorem Z, the statement of `zero_test` in `Main.lean`. -/
alias theorem_Z := CandidateII.Zeros.zero_test

/-- **Text, p. 2** (`Section 1`): the equation has one solution in zK[[z]], holomorphic on the disc. -/
alias unique_solution := CandidateII.Opening.general_equation

/-- **Text, p. 6** (`Section 1`): the determinant of the worked example. -/
alias worked_determinant := CandidateII.Opening.worked_determinant

/-- **Text, p. 7** (`Section 1`): independent functions and an affine relation at -1/2. -/
alias worked_example := CandidateII.Opening.worked_functions_and_values

/-- **Example 1.3** (`ex:paths`): one letter for each label is not enough. -/
alias one_letter_per_label := CandidateII.Joint.Example13.example_1_3

/-- **Text, p. 4** (`Equation (1.2)`): the solution of (1.2) that is holomorphic in `z` and in the parameters together exists, for all complex parameters. -/
alias holomorphic_solution_exists := CandidateII.Bridge.exists_holomorphicSolution

/-- **Text, p. 4** (`Equation (1.2)`): that solution is unique among the jointly holomorphic ones around the same node. -/
alias holomorphic_solution_unique := CandidateII.Bridge.HolomorphicSolution.unique

/-- **Text, p. 4** (`Equation (1.2)`): the solution is the sum of the absolutely convergent series over the words in the substitutions. -/
alias solution_as_sum_over_words := CandidateII.Bridge.word_expansion

/-- **Text, p. 4** (`Equation (1.2)`): the terms of length `k` have absolute sum at most `C₀^(k+1) r₀^(q^k)`, uniformly on compact sets of parameters. -/
alias word_terms_bound := CandidateII.Bridge.word_bound

/-- **Text, p. 4** (`Equation (1.2)`): for fixed `v, w` the solution is unique among the functions that are holomorphic in `z`. -/
alias solution_unique_at_fixed_parameters := CandidateII.Bridge.unique_at_parameters

/-- **Text, p. 4** (`Equation (1.2)`): the numbers of the Main Theorem are the values of the Euler derivatives of its Taylor coefficients `F^{[r,s]}` in the parameters. -/
alias value_of_holomorphic_solution := CandidateII.Bridge.valAt_eq

/-! ### Section 2 -/

/-- **Proposition 2.1** (`loc:criterion`): Proposition 2.1, (K1)-(K3) from (R1)-(R3). -/
alias local_criterion := II174.printed21

/-- **Lemma 2.2** (`loc:curve`): stable extensions of the rational function field. -/
alias stable_extensions := II174.lemma22

/-- **Proposition 2.3** (`loc:exact`): a finite divisor test. -/
alias divisor_test := II176.prop23

/-- **Proposition 2.4** (`loc:nonzero`): Proposition 2.4 (i). -/
alias divisor_class_nonzero := CandidateII.Bridge.nonzero_i

/-- **Proposition 2.4** (`loc:nonzero`): (R1) reduces to distinct indices. -/
alias tests_iff_distinct := CandidateII.Bridge.tests_iff

/-- **Proposition 2.6** (`loc:poly`): independent polynomial inputs. -/
alias independent_polynomials := II172.prop25

/-- **Lemma 2.8** (`loc:finite`): proportionality on cycles. -/
alias cycle_tests := II175.finiteCycles

/-- **Proposition 2.9** (`loc:H`): from cycles and poles to the residual tests. -/
alias cycles_and_poles := II175.prop28

/-- **Corollary 2.10** (`loc:Hcor`): specialization under the cycle and pole tests. -/
alias specialization_under_cycle_tests := II175.cor29204

/-- **Proposition 2.1** (`loc:criterion`): the tests give (K1), (K2) and (K3). -/
alias specialization_to_characteristic_zero := CandidateII.Joint.printedK_of_tests

/-- **Text, p. 13** (`Section 2.3`): the residual test (R2)(a) is a finite linear system. -/
alias finite_test_R2a := CandidateII.Local.Residual.R2a_finite

/-- **Text, p. 13** (`Section 2.3`): the residual test (R2)(b) is a finite set of linear systems. -/
alias finite_test_R2b := CandidateII.Local.Residual.R2b_finite

/-- **Text, p. 13** (`Section 2.3`): the matrix criterion for the residual test (R3). -/
alias finite_test_R3 := CandidateII.Local.Residual.R3_matrix

/-- **Example 2.5** (`loc:pair`): the datum `q = 3`, `ℓ = 2`, `A = 1 - X`, `D = A (X³ - X)` satisfies the hypotheses of Section 1.2. -/
alias pair_example_residual_hypotheses := II218.tests24

/-- **Example 2.5** (`loc:pair`): the first equation of (R2)(a) has the solution `u = X`. -/
alias pair_example_solvable := II218.soluble

/-- **Example 2.5** (`loc:pair`): (H1) holds. -/
alias pair_example_H1 := CandidateII.Local.example_2_5_H1

/-- **Example 2.5** (`loc:pair`): (H3) holds. -/
alias pair_example_H3 := CandidateII.Local.example_2_5_H3

/-- **Example 2.7** (`loc:nonperiod`): the datum `q = 4`, `ℓ = 5`, `A = X - 2`, `B = D = 1` satisfies the hypotheses of Section 1.2. -/
alias nonperiodic_example_residual_hypotheses := II218.tests26

/-- **Example 2.7** (`loc:nonperiod`): the root `2` is not periodic, and the input `X` is the exception. -/
alias nonperiodic_example_root := II218.control26

/-- **Example 2.7** (`loc:nonperiod`): the values of the derivatives are algebraically independent at every point, without a condition on it. -/
alias nonperiodic_example_independence := II218.example26

/-- **Example 2.11** (`loc:example`): the two cubics satisfy the hypotheses of Section 1.2 and not (H1). -/
alias cycle_example_residual_hypotheses := II216.example210

/-- **Example 2.11** (`loc:example`): (H1) fails at the sites `m = m' = 1`. -/
alias cycle_example_not_distinct := CandidateII.Local.example_2_11_not_distinct

/-- **Example 2.11** (`loc:example`): (H2) holds. -/
alias cycle_example_H2 := CandidateII.Local.example_2_11_H2

/-- **Example 2.11** (`loc:example`): (H3) holds. -/
alias cycle_example_H3 := CandidateII.Local.example_2_11_H3

/-! ### Section 3 -/

/-- **Lemma 3.1** (`norm:place`): polynomials for the parameter nodes. -/
alias parameter_polynomials := II120.lemma31

/-- **Lemma 3.2** (`norm:wittlaws`): ghost components, part (b): addition. -/
alias witt_addition_integral := II121.add

/-- **Lemma 3.8** (`norm:wittsub`): Witt subgroups with dense level-zero projection. -/
alias witt_subgroups := II107.wittSubgroup

/-- **Proposition 3.5** (`norm:fiber`): independence of the Witt coordinates. -/
alias witt_coordinates := CandidateII.Joint.witt_coordinates_independent

/-- **Lemma 3.9** (`norm:scalargen`): independence of the scalar coordinates. -/
alias scalar_coordinates := CandidateII.Joint.scalar_coordinates_independent

/-- **Corollary 3.12** (`norm:return`): order of contact, polynomial in the logarithms of the degree and the height. -/
alias contact_in_characteristic_zero := CandidateII.Joint.contact_in_characteristic_zero

/-- **Lemma 3.3** (`norm:size`): size of the map, with the choices in each block. -/
alias map_size := CandidateII.Local.map_size_each_block

/-- **Lemma 3.4** (`norm:diag`): the maps are finite, after the change of coordinates. -/
alias finite_map := CandidateII.Local.maps_finite_changed

/-- **Lemma 3.4** (`norm:diag`): the fibres, as polynomial maps. -/
alias fibre_isomorphism := CandidateII.Local.fibre_isomorphism_changed

/-- **Lemma 3.6** (`norm:rigid`): rigidity of left fractions of additive polynomials. -/
alias rigidity := CandidateII.Local.rigidity_of_fractions

/-- **Lemma 3.7** (`norm:index`): bounded index and density. -/
alias bounded_index := CandidateII.Local.bounded_index_dense

/-- **Lemma 3.10** (`norm:density`): density of the kernels, with the choices in each block. -/
alias kernels_dense := CandidateII.Local.kernels_dense_each_block

/-- **Lemma 3.11** (`norm:translate`): translation of the locus. -/
alias locus_translate := CandidateII.Local.translate_each_block

/-! ### Section 4 -/

/-- **Lemma 4.2** (`arith:box`): a short multiple at the chosen point. -/
alias short_multiple := II211.lemma42

/-- **Lemma 4.3** (`core:height`): heights under affine transport. -/
alias heights_under_transport := II208.lemma43

/-- **Lemma 4.4** (`main:affine`): affine elimination. -/
alias affine_elimination := AffineElimination.affine_elimination

/-- **Proposition 4.1** (`core:criterion`): specialization for a growing family. -/
alias specialization_criterion := CandidateII.Local.specialization_criterion

/-- **Proposition 4.1** (`core:criterion`): the series converge on a common disc. -/
alias specialization_common_disc := CandidateII.Local.common_disc

/-! ### Section 5 -/

/-- **Proposition 5.3** (`core:labels`): labels for a composite base, values. -/
alias composite_labels_values := II261.values

/-- **Corollary 5.5** (`core:orbit`): orbits of a single base. -/
alias orbits_of_one_base := II271.orbit

/-- **Theorem 5.6** (`mixed:weights`): Theorem 5.6 (ii), the constant family alone. -/
alias constant_family_values := CandidateII.Mixed.constants_complex

/-- **Lemma 5.8** (`mixed:diff`): Lemma 5.8 (a). -/
alias divided_differences := CandidateII.Mixed.integral_divided_differences

/-- **Lemma 5.10** (`mixed:diffgen`): genericity of the constant system. -/
alias constant_system_generic := CandidateII.Mixed.const_witt_generic

/-- **Lemma 5.12** (`mixed:transport`): Lemma 5.12 in the complex embedding. -/
alias transport := CandidateII.Mixed.transport_complex

/-- **Lemma 5.12** (`mixed:transport`): Lemma 5.12 at a finite place. -/
alias transport_at_finite_place := CandidateII.Mixed.transport_finite

/-- **Lemma 5.11** (`mixed:gluing`): joint independence with the constant system. -/
alias joint_coordinates := CandidateII.Joint.joint_coordinates_independent

/-- **Proposition 5.3** (`core:labels`): composite labels, one index. -/
alias composite_labels := CandidateII.Joint.Labels.labels_one_index

/-- **Proposition 5.3** (`core:labels`): composite labels, several indices. -/
alias composite_labels_several_indices := CandidateII.Joint.Labels.labels_several_indices

/-- **Proposition 5.3** (`core:labels`): the rank at all positive powers. -/
alias composite_labels_all_powers := CandidateII.Joint.Labels.rank_at_all_positive_powers

/-- **Example 5.4** (`core:failed-separation`): the separation of the orbits fails. -/
alias separation_fails := CandidateII.Joint.separation_fails

/-- **Corollary 5.5** (`core:orbit`): no equation in one base. -/
alias no_one_base_equation := CandidateII.Joint.no_one_base_equation

/-- **Lemma 5.9** (`mixed:reduction`): the first dependence, for the finite system of the text. -/
alias first_dependence := CandidateII.Joint.finite_actual_dependence

/-- **Corollary 5.13** (`ext:longer-test`): the longer test, complex places. -/
alias longer_test_complex := CandidateII.Joint.Long.corollary_5_13_complex

/-- **Corollary 5.13** (`ext:longer-test`): the longer test, finite places. -/
alias longer_test_finite := CandidateII.Joint.Long.corollary_5_13_finite

/-- **Example 5.14** (`ext:third-test`): the example for the third equation. -/
alias third_equation := CandidateII.Joint.Long.ThirdEquation.example_5_14

/-- **Remark 5.7** (`mixed:scope`): the sentences on the words in the substitutions and the condition on their dilations. -/
alias word_dilations_face_condition := CandidateII.Local.words_face_condition

/-! ### Section 6 -/

/-- **Theorem 6.1** (`profiles:depth`): uniform depth. -/
alias uniform_depth := II228.theorem61

/-- **Theorem 6.2** (`profiles:direct`): a criterion for algebraic values. -/
alias algebraic_value_criterion := II230.direct

/-- **Corollary 6.3** (`profiles:loss`): total loss of rank. -/
alias total_loss := II226.loss

/-- **Corollary 6.4** (`profiles:test`): a test on two zero sets, necessity. -/
alias zero_test_necessary := II222.necessary

/-- **Corollary 6.4** (`profiles:test`): a test on two zero sets, sufficiency. -/
alias zero_test_sufficient := II222.sufficient

/-- **Theorem 6.1** (`profiles:depth`): one depth for all labels, with the printed bound and every order of differentiation. -/
alias uniform_depth_printed := CandidateII.Zeros.uniform_depth

/-- **Corollary 6.3** (`profiles:loss`): total loss of rank, with the printed series. -/
alias total_loss_of_rank := CandidateII.Zeros.corollary_6_3

/-- **Proposition 6.5** (`profiles:centres`): exceptional points for all labels (without the word computable). -/
alias exceptional_points := CandidateII.Zeros.proposition_6_5

/-- **Corollary 6.4** (`profiles:test`): the test on two zero sets in the setting of Section 6. -/
alias two_zero_sets := CandidateII.Zeros.corollary_6_4

/-! ### Appendix A -/

/-- **Lemma A.2** (`mult:compare`): comparison under the power map. -/
alias power_map_comparison := A167.compareStatement

/-- **Lemma A.3** (`mult:projection`): finite projection of a graph. -/
alias finite_projection := StableII.projection

/-- **Lemma A.4** (`mult:cut`): cutting with a prescribed order. -/
alias cutting := StableII.cutHT

/-- **Lemma A.5** (`mult:hilbert`): upper bound for the Hilbert function. -/
alias hilbert_upper := A173.hilbertUpper

/-- **Lemma A.5** (`mult:hilbert`): lower bound. -/
alias hilbert_lower := A186.hilbertLower

/-- **Lemma A.6** (`mult:separation`): separation at a bounded degree. -/
alias separation := II187.separation

end MahlerEquations.ArticleII
