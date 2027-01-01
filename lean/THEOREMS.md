# Selected statements for readers

For the extended source list see [INDEX.md](INDEX.md). This selection differs from the [public audit list](verification/PublicAudit.lean).

Generated from `theorems.json`. The principal theorems are in `MahlerEquations/Article{I,II}/Main.lean`, with additional entries in `Results.lean` and, for Article I, `PublishedInputs.lean`. Names are given without the prefix `MahlerEquations.ArticleI.` or `MahlerEquations.ArticleII.`. For a principal theorem the name `theorem_9_2_b`, `corollary_1_1`, etc. (third column) is an alias.

## Article I, principal theorems

| Statement | Public name | Alias |
|---|---|---|
| Abstract, first paragraph | `opening_series_relations` | `abstract_statement` |
| Section 1.3 | `smooth_exponent_series_transcendental` | `introduction_value` |
| Section 1, "Functional rank" | `functional_rank_eq_class_rank` | `functional_rank` |
| Theorem A | `rank_preservation` | `theorem_A` |
| Theorem B | `valuation_weights_rank_and_ideal` | `theorem_B` |
| Corollary 1.1 | `valuation_polynomials_rank` | `corollary_1_1` |
| Corollary 1.1 | `valuation_monomials_algebraicIndependent` | `corollary_1_1_monomials` |
| Corollary 1.2 | `smooth_lambert_sums_algebraicIndependent` | `corollary_1_2` |
| Corollary 1.2 | `smooth_lambert_sums_one_half` | `corollary_1_2_half` |
| From `𝓕` to symbols | `exists_symbols` | `symbols_of_list` |
| Theorem 2.1 (a) | `symbols_functional_rank` | `theorem_2_1_a` |
| Theorem 2.1 (b) | `symbols_values_of_pisot_salem` | `theorem_2_1_b` |
| Theorem 2.1 (c) | `symbols_values_at_common_place` | `theorem_2_1_c` |
| Theorem 2.8 | `symbols_values_of_two_prime_faces` | `theorem_2_8` |
| Theorem 5.1 | `zero_estimate_of_fixed_list` | `theorem_5_1` |
| Theorem 6.3 | `symbols_values_of_strict_cover` | `theorem_6_3` |
| Theorem 8.1, under the support condition of Theorem 6.3 | `lower_bound_of_strict_cover` | `theorem_8_1_cover` |
| Theorem 8.1, under the support condition of Theorem 2.8 | `lower_bound_of_two_prime_faces` | `theorem_8_1_face` |
| One common prime | `lower_bound_of_common_prime` | `common_prime` |
| Theorem 9.2 as stated in the introduction | `rank_preservation_of_finite_trace` | `theorem_9_2_introduction` |
| Theorem 9.2 (a), (c) | `finite_trace_values_and_bound` | `theorem_9_2_ac` |
| Theorem 9.2 (b) | `finite_trace_linear_bound` | `theorem_9_2_b` |
| Theorem 14.1 | `polynomial_seed_values` | `theorem_14_1` |
| Theorem 14.1 | `polynomial_seed_lower_bound` | `theorem_14_1_measure` |
| The series displayed after Theorem 14.1 | `three_prime_series_transcendental` | `series_after_14_1` |
| Corollary 14.4 | `polynomial_seed_values_at_place` | `corollary_14_4` |
| Corollary 14.4 | `polynomial_seed_lower_bound_at_place` | `corollary_14_4_measure` |
| Corollary 15.4 | `valuation_weights_at_place` | `corollary_15_4` |
| Corollary 17.3 | `common_place_of_contracting_place` | `corollary_17_3` |

## Article I, other results

| Statement | Label | Public name | Content |
|---|---|---|---|
| Theorem A | `toc:rank` | `rank_preservation_of_inputs` | with input (a) and input (b) as a hypothesis |
| Theorem A | `toc:rank` | `rank_preservation_two_directions` | case (1), two exponent directions, in the given complex embedding |
| Theorem A | `toc:rank` | `rank_preservation_two_directions_at_place` | case (1) at every contracting place |
| Theorem A | `toc:rank` | `rank_preservation_pisot_salem` | case (2), the Pisot-Salem condition |
| Theorem A | `toc:rank` | `rank_preservation_polynomial` | case (3), polynomial right-hand sides, in the given complex embedding |
| Theorem A | `toc:rank` | `rank_preservation_polynomial_at_place` | case (3) at every contracting place |
| Theorem A | `toc:rank` | `pisot_salem_integer_reciprocal` | the points 1/b |
| Theorem A | `toc:rank` | `pisot_salem_sqrt_two` | the point 1/√2 |
| 2.1 (b) | `main` | `symbols_values_of_pisot_salem_of_evertse` | with input (a) as a hypothesis |
| 2.1 (c) | `main` | `symbols_values_at_common_place_of_evertse` | with input (a) as a hypothesis |
| 2.3 | `scalar` | `scalar_values_at_place` | values of one solution, two exponent directions, every contracting place |
| 2.3 | `scalar` | `scalar_rational_iff` | when the solution is rational |
| 2.3 | `scalar` | `scalar_functional_transcendental` | otherwise it is transcendental over K(z) |
| 2.4 | `affine` | `affine_elimination` | affine elimination |
| 2.5 | `liftdegree` | `lifting_without_degree_increase` | lifting relations without increasing the degree, in the cases of the article |
| 2.6 | `homlift` | `homogeneous_lifting` | homogeneous lifting, in the cases of the article |
| 2.7 | `jetcor` | `euler_derivatives_rank_and_ideal` | Euler derivatives at a point with (PS) |
| 2.7 | `jetcor` | `ordinary_derivatives_rank` | ordinary derivatives at a point with (PS) |
| 2.8 | `face` | `face_criterion` | the two-prime face criterion in the notation of the section |
| 3.1 | `seed` | `seed_expansion_unique` | uniqueness of the seed expansion |
| 3.3 | `ev` | `minimal_sums` | minimal sums; through the imported subspace theorem |
| 4.1 | `gaplemma` | `taylor_gap` | first assertion, archimedean places |
| 4.1 | `gaplemma` | `taylor_gap_ultrametric` | first assertion, finite places |
| 4.1 | `gaplemma` | `product_formula_gap` | second assertion |
| 5.1 | `fixedorder` | `order_of_contact` | the order of contact of a fixed list |
| 5.2 | `fixedspace` | `order_of_contact_fixed_space` | the subspace fixed by the rotations |
| 5.6 | `onestepfixed` | `one_elimination_step_zero_slope` | one elimination step at slope zero |
| 6.3 | `paircones` | `symbols_values_of_strict_cover_of_evertse` | with input (a) as a hypothesis |
| 8.1 | `localbound` | `lower_bound_of_strict_cover_of_evertse` | with input (a) as a hypothesis |
| 8.3 | `twodirections` | `two_exponent_directions` | Corollary 8.3, a common denominator in two directions |
| 8.4 | `width` | `width_mul` | width of a product |
| 8.4 | `width` | `exponent_span_of_dvd` | exponent span of a divisor |
| 8.5 | `diffspan` | `exponent_span_of_solution` | the support of the reduced denominator lies in L(P_1)+...+L(P_t) |
| 8.6 | `twoforms` | `dim_iff_lcm` | (i) iff (ii) |
| 8.6 | `twoforms` | `dim_iff_two_base_operator` | (i) iff (iii) |
| 8.6 | `twoforms` | `dim_iff_equations` | (iv) implies (i) |
| 8.8 | `twobases` | `two_base_operator_example` | the product operator of the example |
| 8.8 | `twobases` | `not_two_dilations` | no equation with two dilations |
| 9.1 | `thininv` | `limiting_support_sup` | limiting support of a sum of spaces |
| 9.1 | `thininv` | `limiting_support_of_classes` | the limiting support depends on the classes only |
| 9.2 | `thin` | `finite_trace_ac` | Theorem 9.2 (a) and (c) |
| 9.2 (b) | `thin` | `finite_trace_linear_bound_of_evertse` | with input (a) as a hypothesis |
| 9.2 (b) | `thin` | `finite_trace_linear_bound_unconditional` | without hypotheses |
| 9.3 | `thintest` | `trace_finite_of_rays` | Proposition 9.3 (b), (iii) implies (i) |
| 9.3 | `thintest` | `trace_finite_of_restriction` | the sufficient condition after Proposition 9.3 |
| 9.5 | `steps` | `several_bases` | Corollary 9.5 (a) and (c) |
| 9.5 | `steps` | `example_six_ten_fifteen` | the bases 6, 10, 15 |
| 9.6 | `thinfam` | `families_of_regions` | Lemma 9.6, the choice |
| 9.8 | `thinphase` | `simultaneous_phases` | Lemma 9.8 |
| 9.11 | `thinpet` | `linear_pluennecke` | Lemma 9.11 |
| 9.11 | `thinpet` | `linear_pluennecke_lower` | its consequence |
| 9.14 | `thintiming` | `nested_scales` | Lemma 9.14 (i) for m ≥ 2 |
| 9.14 | `thintiming` | `nested_scales_persist` | Lemma 9.14 (ii) |
| 10.2 | `rationalband` | `rational_operators_band` | rational operators satisfy the strong band condition |
| 10.3 | `prefixlemma` | `prefix_estimate` | prefix estimate at the contracting places |
| 13.2 | `rotclasses` | `rotation_of_classes` | rotation of classes |
| Section 14 | `sp:t` | `three_prime_series_transcendental_of_logarithms` | with input (b) as a hypothesis |
| 14.1 | `sp:t` | `polynomial_seed_values_of_logarithms` | with input (b) as a hypothesis |
| 14.1 | `sp:t` | `polynomial_seed_lower_bound_of_logarithms` | with input (b) as a hypothesis |
| 14.1 | `sp:t` | `polynomial_seed_measure` | the lower bound of Theorem 14.1 |
| 14.2 | `sp:mod` | `small_exponent_moduli` | moduli with small group exponent |
| 14.2 | `sp:mod` | `small_exponent_residues` | number of residues |
| 14.4 | `sp:finite` | `polynomial_seed_values_at_place_of_logarithms` | with input (b) as a hypothesis |
| 14.4 | `sp:finite` | `polynomial_seed_lower_bound_at_place_of_logarithms` | with input (b) as a hypothesis |
| 15.1 | `coprimebases` | `pairwise_coprime_bases` | pairwise coprime bases |
| 15.2 | `valperiod` | `periodicity_test` | periodicity test |
| 15.3 | `valcontact` | `uniform_contact` | uniform contact |
| 15.4 | `valfinite` | `valuation_weights_finite_place` | Theorem B at every contracting place |
| 16.1 | `grid:convex` | `convex_regions` | convex regions and omitted columns, values |
| 16.1 | `grid:convex` | `convex_regions_functions` | the same for functions |
| 16.2 | `firstpowers` | `first_powers_polynomial_seed` | the first N powers, polynomial inputs |
| 16.2 | `firstpowers` | `first_powers_finite_trace` | the first N powers under Theorem 9.2 |
| 16.4 | `rectangle` | `rectangle_functions` | boundary of a rectangle, functions |
| 16.4 | `rectangle` | `rectangle_values` | boundary of a rectangle, at most two primes |
| 16.5 | `orbitcriterion` | `orbit_relation` | orbit criterion, the relation |
| 16.5 | `orbitcriterion` | `orbit_converse` | orbit criterion, converse |
| 16.7 | `rotdiff` | `rotated_differences` | rotated differences, part 1 |
| 16.8 | `movedpoints` | `moved_points_one` | points moved by a local automorphism, part 1 |
| 16.8 | `movedpoints` | `moved_points_complex` | part 3 |
| 16.8 | `movedpoints` | `moved_points_opposite` | part 4 |
| 17.1 | `equivCL` | `rank_iff_lifting` | rank preservation is equivalent to lifting |
| 17.3 | `singleorbit` | `common_place_of_contracting_place_of_evertse` | with input (a) as a hypothesis |
| 17.3 | `singleorbit` | `common_place_any_field` | first assertion |

## Article II, principal theorems

| Statement | Public name | Alias |
|---|---|---|
| Abstract, first statement | `opening_series_algebraicIndependent` | `abstract_statement` |
| Corollary 1.1 | `universal_example_algebraicIndependent` | `corollary_1_1` |
| Corollary 1.2 | `weighted_example_algebraicIndependent` | `corollary_1_2` |
| The equation (1.2) | `solves_iff` | `equation_1_2` |
| The hypotheses of Section 1.2 | `residual_hypotheses_iff` | `hypotheses_1_2` |
| The pivot condition (1.3) | `pivot_iff` | `pivot_1_3` |
| Vertices | `vertex_iff` | `vertex_def` |
| The observed numbers | `value_iff` | `value_def` |
| The observed numbers at any place | `value_at_place_iff` | `value_def_place` |
| Main Theorem, independence | `independence_with_pivot` | `main_theorem_independence` |
| Main Theorem, rank at every point | `rank_and_ideal_without_pivot` | `main_theorem_rank` |
| Remark 4.5 | `main_theorem_at_finite_place` | `remark_4_5_finite` |
| Proposition 2.4 | `divisor_class_nonvanishing` | `proposition_2_4` |
| The rational functions regular at `0` and at `α` | `regular_value_iff` | `reg_def` |
| Corollary 5.1 | `lifting_of_relations` | `corollary_5_1` |
| Corollary 5.1 | `lifting_of_relations_at_finite_place` | `corollary_5_1_finite` |
| Corollary 5.2 | `functions_algebraicIndependent` | `corollary_5_2` |
| Corollary 5.2, last sentence | `hypertranscendental` | `corollary_5_2_hypertranscendental` |
| The constant equations of Theorem 5.6 | `constant_weight_equation` | `equation_of_W` |
| Theorem 5.6 | `mixed_weights` | `theorem_5_6_infinite` |
| Theorem 5.6 | `mixed_weights_at_finite_place` | `theorem_5_6_finite` |
| The example of Section 1.6 | `mixed_example_algebraicIndependent` | `example_1_6` |
| The ranks (1.7) and the last statement of the example of Section 1.6 | `mixed_example_ranks` | `example_1_6_ranks` |
| Theorem A.1, the bound (A.1) | `multiplicity_estimate` | `theorem_A_1` |
|  | `multiplicity_estimate_logarithmic` | `theorem_A_1_logarithmic` |

## Article II, other results

| Statement | Label | Public name | Content |
|---|---|---|---|
| 1.1 | `ex:universal` | `universal_example_euler_derivatives` | the values of the derivatives `θ^j U`, as printed, for the power series solution |
| 1.2 | `ext:example` | `weighted_example_euler_derivatives` | the same for the family `G_{c,e}`, with `θ^j` |
| 2.1 | `loc:criterion` | `local_criterion` | Proposition 2.1, (K1)-(K3) from (R1)-(R3) |
| 2.2 | `loc:curve` | `stable_extensions` | stable extensions of the rational function field |
| 2.3 | `loc:exact` | `divisor_test` | a finite divisor test |
| 2.4 | `loc:nonzero` | `divisor_class_nonzero` | Proposition 2.4 (i) |
| 2.4 | `loc:nonzero` | `tests_iff_distinct` | (R1) reduces to distinct indices |
| 2.6 | `loc:poly` | `independent_polynomials` | independent polynomial inputs |
| 2.8 | `loc:finite` | `cycle_tests` | proportionality on cycles |
| 2.9 | `loc:H` | `cycles_and_poles` | from cycles and poles to the residual tests |
| 2.10 | `loc:Hcor` | `specialization_under_cycle_tests` | specialization under the cycle and pole tests |
| 3.1 | `norm:place` | `parameter_polynomials` | polynomials for the parameter nodes |
| 3.2 | `norm:wittlaws` | `witt_addition_integral` | ghost components, part (b): addition |
| 3.8 | `norm:wittsub` | `witt_subgroups` | Witt subgroups with dense level-zero projection |
| 4.2 | `arith:box` | `short_multiple` | a short multiple at the chosen point |
| 4.3 | `core:height` | `heights_under_transport` | heights under affine transport |
| 4.4 | `main:affine` | `affine_elimination` | affine elimination |
| 5.3 | `core:labels` | `composite_labels_values` | labels for a composite base, values |
| 5.5 | `core:orbit` | `orbits_of_one_base` | orbits of a single base |
| 5.6 | `mixed:weights` | `constant_family_values` | Theorem 5.6 (ii), the constant family alone |
| 5.8 | `mixed:diff` | `divided_differences` | Lemma 5.8 (a) |
| 5.10 | `mixed:diffgen` | `constant_system_generic` | genericity of the constant system |
| 5.12 | `mixed:transport` | `transport` | Lemma 5.12 in the complex embedding |
| 5.12 | `mixed:transport` | `transport_at_finite_place` | Lemma 5.12 at a finite place |
| 6.1 | `profiles:depth` | `uniform_depth` | uniform depth |
| 6.2 | `profiles:direct` | `algebraic_value_criterion` | a criterion for algebraic values |
| 6.3 | `profiles:loss` | `total_loss` | total loss of rank |
| 6.4 | `profiles:test` | `zero_test_necessary` | a test on two zero sets, necessity |
| 6.4 | `profiles:test` | `zero_test_sufficient` | a test on two zero sets, sufficiency |
| A.2 | `mult:compare` | `power_map_comparison` | comparison under the power map |
| A.3 | `mult:projection` | `finite_projection` | finite projection of a graph |
| A.4 | `mult:cut` | `cutting` | cutting with a prescribed order |
| A.5 | `mult:hilbert` | `hilbert_upper` | upper bound for the Hilbert function |
| A.5 | `mult:hilbert` | `hilbert_lower` | lower bound |
| A.6 | `mult:separation` | `separation` | separation at a bounded degree |

