import MahlerEquations.ArticleI.Results

/-!
# Article I: the results under their printed numbers

A number has a name here if one theorem of `Results.lean` has the whole printed statement, or the whole part that the name gives. The principal theorems
have theirs at the end of `Main.lean`. For the other numbers see `INDEX.md`.
-/

set_option autoImplicit false

namespace MahlerEquations.ArticleI

@[inherit_doc affine_elimination] alias lemma_2_4 := affine_elimination
@[inherit_doc lifting_without_degree_increase] alias corollary_2_5 := lifting_without_degree_increase
@[inherit_doc homogeneous_lifting] alias corollary_2_6 := homogeneous_lifting
@[inherit_doc seed_lemma] alias lemma_3_1 := seed_lemma
@[inherit_doc rational_operator_criterion] alias lemma_3_2 := rational_operator_criterion
@[inherit_doc minimal_sums] alias lemma_3_3 := minimal_sums
@[inherit_doc product_formula_gap] alias lemma_4_1_2 := product_formula_gap
@[inherit_doc order_of_contact_fixed_space] alias proposition_5_2 := order_of_contact_fixed_space
@[inherit_doc edge_detection] alias lemma_5_3 := edge_detection
@[inherit_doc pole_check] alias lemma_5_4 := pole_check
@[inherit_doc increment_tests] alias lemma_5_5 := increment_tests
@[inherit_doc one_elimination_step] alias lemma_5_6 := one_elimination_step
@[inherit_doc rotated_copies] alias lemma_5_8 := rotated_copies
@[inherit_doc simultaneous_elimination] alias lemma_5_9 := simultaneous_elimination
@[inherit_doc elimination_after_rotation] alias lemma_5_10 := elimination_after_rotation
@[inherit_doc short_multiples] alias lemma_6_1 := short_multiples
@[inherit_doc transfer_to_polynomials] alias lemma_6_2 := transfer_to_polynomials
@[inherit_doc score_bound] alias lemma_7_1 := score_bound
@[inherit_doc area_bound] alias lemma_7_2 := area_bound
@[inherit_doc angle_stage] alias lemma_7_3 := angle_stage
@[inherit_doc ray_minors] alias lemma_7_4 := ray_minors
@[inherit_doc two_exponent_directions] alias corollary_8_3 := two_exponent_directions
@[inherit_doc exponent_differences] alias proposition_8_5 := exponent_differences
@[inherit_doc trace_recognition] alias proposition_9_3 := trace_recognition
@[inherit_doc several_bases_linear_bound] alias corollary_9_5 := several_bases_linear_bound
@[inherit_doc families_of_regions_printed] alias lemma_9_6 := families_of_regions_printed
@[inherit_doc short_relations] alias lemma_9_7 := short_relations
@[inherit_doc simultaneous_phases_of_families] alias lemma_9_8 := simultaneous_phases_of_families
@[inherit_doc packet_lemma] alias lemma_9_9 := packet_lemma
@[inherit_doc compression_list] alias lemma_9_10 := compression_list
@[inherit_doc rank_of_list_for_choice] alias proposition_9_12 := rank_of_list_for_choice
@[inherit_doc specialization_from_packets] alias lemma_9_13 := specialization_from_packets
@[inherit_doc nested_scales_timing] alias lemma_9_14_i := nested_scales_timing
@[inherit_doc nested_scales_persist_from_one] alias lemma_9_14_ii := nested_scales_persist_from_one
@[inherit_doc band_measure] alias theorem_10_1_measure := band_measure
@[inherit_doc rational_operators_band] alias lemma_10_2 := rational_operators_band
@[inherit_doc prefix_estimate] alias lemma_10_3 := prefix_estimate
@[inherit_doc coefficient_window] alias lemma_11_2 := coefficient_window
@[inherit_doc leading_term_detected] alias lemma_12_1 := leading_term_detected
@[inherit_doc one_descent_step] alias lemma_13_1 := one_descent_step
@[inherit_doc rotation_of_classes] alias lemma_13_2 := rotation_of_classes
@[inherit_doc lower_bound_of_pisot_salem] alias corollary_13_3 := lower_bound_of_pisot_salem
@[inherit_doc sparse_contact_printed] alias lemma_14_3 := sparse_contact_printed
@[inherit_doc pairwise_coprime_bases] alias corollary_15_1 := pairwise_coprime_bases
@[inherit_doc periodicity_test] alias lemma_15_2 := periodicity_test
@[inherit_doc uniform_contact] alias lemma_15_3 := uniform_contact
@[inherit_doc orbit_criterion] alias proposition_16_5 := orbit_criterion
@[inherit_doc rotated_differences_in_class] alias lemma_16_7_1 := rotated_differences_in_class
@[inherit_doc rotated_differences_several] alias lemma_16_7_2 := rotated_differences_several
@[inherit_doc moved_points_one] alias corollary_16_8_1 := moved_points_one
@[inherit_doc moved_points_two_adic] alias corollary_16_8_2 := moved_points_two_adic
@[inherit_doc moved_points_complex] alias corollary_16_8_3 := moved_points_complex
@[inherit_doc moved_points_opposite] alias corollary_16_8_4 := moved_points_opposite
@[inherit_doc periodic_weights] alias corollary_16_10 := periodic_weights
@[inherit_doc parameter_derivatives] alias corollary_16_11 := parameter_derivatives
@[inherit_doc joint_seeds] alias corollary_16_12 := joint_seeds
@[inherit_doc rank_iff_lifting] alias proposition_17_1 := rank_iff_lifting
@[inherit_doc small_weights_outside] alias proposition_17_2 := small_weights_outside

end MahlerEquations.ArticleI
