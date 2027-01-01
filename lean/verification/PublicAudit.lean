import Lean
import MahlerEquations

/-!
# Audit of the public theorems

For each public name this file prints one line `PUBLIC <name> | <axioms> | <third-party proofs reached>`. The last part comes from
the graph of constants: a theorem reaches a third-party library if its proof or its statement, or anything that these use,
directly or not, is declared in a module of that library. `#print axioms` cannot show this.
The build fails if a name is missing, if it is not a theorem, or if it uses an axiom other than `propext`, `Classical.choice`,
`Quot.sound`. `scripts/verify.sh` compares the lines with `verification/expected.txt`.
-/

open Lean Elab Command

namespace PublicAudit

def names : List Name := [
  `MahlerEquations.ArticleI.opening_series_relations,
  `MahlerEquations.ArticleI.smooth_exponent_series_transcendental,
  `MahlerEquations.ArticleI.functional_rank_eq_class_rank,
  `MahlerEquations.ArticleI.rank_preservation,
  `MahlerEquations.ArticleI.valuation_weights_rank_and_ideal,
  `MahlerEquations.ArticleI.valuation_polynomials_rank,
  `MahlerEquations.ArticleI.valuation_monomials_algebraicIndependent,
  `MahlerEquations.ArticleI.smooth_lambert_sums_algebraicIndependent,
  `MahlerEquations.ArticleI.smooth_lambert_sums_one_half,
  `MahlerEquations.ArticleI.exists_symbols,
  `MahlerEquations.ArticleI.symbols_functional_rank,
  `MahlerEquations.ArticleI.symbols_values_of_pisot_salem,
  `MahlerEquations.ArticleI.symbols_values_at_common_place,
  `MahlerEquations.ArticleI.symbols_values_of_two_prime_faces,
  `MahlerEquations.ArticleI.zero_estimate_of_fixed_list,
  `MahlerEquations.ArticleI.symbols_values_of_strict_cover,
  `MahlerEquations.ArticleI.lower_bound_of_strict_cover,
  `MahlerEquations.ArticleI.lower_bound_of_two_prime_faces,
  `MahlerEquations.ArticleI.lower_bound_of_common_prime,
  `MahlerEquations.ArticleI.rank_preservation_of_finite_trace,
  `MahlerEquations.ArticleI.finite_trace_values_and_bound,
  `MahlerEquations.ArticleI.finite_trace_linear_bound,
  `MahlerEquations.ArticleI.polynomial_seed_values,
  `MahlerEquations.ArticleI.polynomial_seed_lower_bound,
  `MahlerEquations.ArticleI.three_prime_series_transcendental,
  `MahlerEquations.ArticleI.polynomial_seed_values_at_place,
  `MahlerEquations.ArticleI.polynomial_seed_lower_bound_at_place,
  `MahlerEquations.ArticleI.valuation_weights_at_place,
  `MahlerEquations.ArticleI.common_place_of_contracting_place,
  `MahlerEquations.ArticleII.opening_series_algebraicIndependent,
  `MahlerEquations.ArticleII.universal_example_algebraicIndependent,
  `MahlerEquations.ArticleII.weighted_example_algebraicIndependent,
  `MahlerEquations.ArticleII.solves_iff,
  `MahlerEquations.ArticleII.residual_hypotheses_iff,
  `MahlerEquations.ArticleII.pivot_iff,
  `MahlerEquations.ArticleII.vertex_iff,
  `MahlerEquations.ArticleII.value_iff,
  `MahlerEquations.ArticleII.value_at_place_iff,
  `MahlerEquations.ArticleII.independence_with_pivot,
  `MahlerEquations.ArticleII.rank_and_ideal_without_pivot,
  `MahlerEquations.ArticleII.main_theorem_at_finite_place,
  `MahlerEquations.ArticleII.divisor_class_nonvanishing,
  `MahlerEquations.ArticleII.regular_value_iff,
  `MahlerEquations.ArticleII.lifting_of_relations,
  `MahlerEquations.ArticleII.lifting_of_relations_at_finite_place,
  `MahlerEquations.ArticleII.functions_algebraicIndependent,
  `MahlerEquations.ArticleII.hypertranscendental,
  `MahlerEquations.ArticleII.constant_weight_equation,
  `MahlerEquations.ArticleII.mixed_weights,
  `MahlerEquations.ArticleII.mixed_weights_at_finite_place,
  `MahlerEquations.ArticleII.mixed_example_algebraicIndependent,
  `MahlerEquations.ArticleII.mixed_example_ranks,
  `MahlerEquations.ArticleII.multiplicity_estimate,
  `MahlerEquations.ArticleII.multiplicity_estimate_logarithmic,
  `MahlerEquations.ArticleI.rank_preservation_of_inputs,
  `MahlerEquations.ArticleI.symbols_values_of_pisot_salem_of_evertse,
  `MahlerEquations.ArticleI.symbols_values_at_common_place_of_evertse,
  `MahlerEquations.ArticleI.symbols_values_of_strict_cover_of_evertse,
  `MahlerEquations.ArticleI.lower_bound_of_strict_cover_of_evertse,
  `MahlerEquations.ArticleI.polynomial_seed_values_of_logarithms,
  `MahlerEquations.ArticleI.polynomial_seed_lower_bound_of_logarithms,
  `MahlerEquations.ArticleI.three_prime_series_transcendental_of_logarithms,
  `MahlerEquations.ArticleI.polynomial_seed_values_at_place_of_logarithms,
  `MahlerEquations.ArticleI.polynomial_seed_lower_bound_at_place_of_logarithms,
  `MahlerEquations.ArticleI.common_place_of_contracting_place_of_evertse,
  `MahlerEquations.ArticleI.finite_trace_linear_bound_of_evertse,
  `MahlerEquations.ArticleI.finite_trace_linear_bound_unconditional,
  `MahlerEquations.ArticleI.rank_upper_bound,
  `MahlerEquations.ArticleI.rank_upper_bound_at_place,
  `MahlerEquations.ArticleI.conjectureC_iff_independent_basis,
  `MahlerEquations.ArticleI.opening_values,
  `MahlerEquations.ArticleI.opening_values_two_adic,
  `MahlerEquations.ArticleI.ordered_factorizations,
  `MahlerEquations.ArticleI.divisor_series,
  `MahlerEquations.ArticleI.opening_grid,
  `MahlerEquations.ArticleI.ordered_factorizations_support,
  `MahlerEquations.ArticleI.rank_preservation_two_directions,
  `MahlerEquations.ArticleI.rank_preservation_two_directions_at_place,
  `MahlerEquations.ArticleI.rank_preservation_pisot_salem,
  `MahlerEquations.ArticleI.rank_preservation_polynomial,
  `MahlerEquations.ArticleI.rank_preservation_polynomial_at_place,
  `MahlerEquations.ArticleI.pisot_salem_integer_reciprocal,
  `MahlerEquations.ArticleI.pisot_salem_sqrt_two,
  `MahlerEquations.ArticleI.scalar_values_at_place,
  `MahlerEquations.ArticleI.scalar_rational_iff,
  `MahlerEquations.ArticleI.scalar_functional_transcendental,
  `MahlerEquations.ArticleI.affine_elimination,
  `MahlerEquations.ArticleI.lifting_without_degree_increase,
  `MahlerEquations.ArticleI.homogeneous_lifting,
  `MahlerEquations.ArticleI.euler_derivatives_rank_and_ideal,
  `MahlerEquations.ArticleI.ordinary_derivatives_rank,
  `MahlerEquations.ArticleI.face_criterion,
  `MahlerEquations.ArticleI.further_places_criterion,
  `MahlerEquations.ArticleI.further_places,
  `MahlerEquations.ArticleI.coprime_bases_values,
  `MahlerEquations.ArticleI.coprime_bases_values_complex,
  `MahlerEquations.ArticleI.pisot_salem_test,
  `MahlerEquations.ArticleI.seed_expansion_unique,
  `MahlerEquations.ArticleI.minimal_sums,
  `MahlerEquations.ArticleI.seed_expansion_criterion,
  `MahlerEquations.ArticleI.seed_expansion_exists,
  `MahlerEquations.ArticleI.rational_operator_criterion,
  `MahlerEquations.ArticleI.seed_lemma,
  `MahlerEquations.ArticleI.taylor_gap,
  `MahlerEquations.ArticleI.taylor_gap_ultrametric,
  `MahlerEquations.ArticleI.product_formula_gap,
  `MahlerEquations.ArticleI.order_of_contact,
  `MahlerEquations.ArticleI.order_of_contact_fixed_space,
  `MahlerEquations.ArticleI.one_elimination_step_zero_slope,
  `MahlerEquations.ArticleI.increment_tests,
  `MahlerEquations.ArticleI.one_elimination_step,
  `MahlerEquations.ArticleI.unions_of_subspaces_stabilize,
  `MahlerEquations.ArticleI.unions_of_subspaces_unique,
  `MahlerEquations.ArticleI.rotated_copies,
  `MahlerEquations.ArticleI.simultaneous_elimination,
  `MahlerEquations.ArticleI.elimination_after_rotation,
  `MahlerEquations.ArticleI.edge_detection,
  `MahlerEquations.ArticleI.pole_check,
  `MahlerEquations.ArticleI.independence_from_density,
  `MahlerEquations.ArticleI.transfer_to_polynomials,
  `MahlerEquations.ArticleI.partition_of_denominator,
  `MahlerEquations.ArticleI.partition_of_denominator_values,
  `MahlerEquations.ArticleI.short_multiples,
  `MahlerEquations.ArticleI.score_bound,
  `MahlerEquations.ArticleI.area_bound,
  `MahlerEquations.ArticleI.angle_stage,
  `MahlerEquations.ArticleI.ray_minors,
  `MahlerEquations.ArticleI.two_exponent_directions,
  `MahlerEquations.ArticleI.width_mul,
  `MahlerEquations.ArticleI.exponent_span_of_dvd,
  `MahlerEquations.ArticleI.exponent_span_of_solution,
  `MahlerEquations.ArticleI.dim_iff_lcm,
  `MahlerEquations.ArticleI.dim_iff_two_base_operator,
  `MahlerEquations.ArticleI.dim_iff_equations,
  `MahlerEquations.ArticleI.two_base_operator_example,
  `MahlerEquations.ArticleI.not_two_dilations,
  `MahlerEquations.ArticleI.indecomposable_exponents,
  `MahlerEquations.ArticleI.twisted_products,
  `MahlerEquations.ArticleI.four_conditions,
  `MahlerEquations.ArticleI.limiting_support_sup,
  `MahlerEquations.ArticleI.limiting_support_of_classes,
  `MahlerEquations.ArticleI.finite_trace_ac,
  `MahlerEquations.ArticleI.trace_finite_of_rays,
  `MahlerEquations.ArticleI.trace_finite_of_restriction,
  `MahlerEquations.ArticleI.several_bases,
  `MahlerEquations.ArticleI.example_six_ten_fifteen,
  `MahlerEquations.ArticleI.families_of_regions,
  `MahlerEquations.ArticleI.simultaneous_phases,
  `MahlerEquations.ArticleI.linear_pluennecke,
  `MahlerEquations.ArticleI.linear_pluennecke_lower,
  `MahlerEquations.ArticleI.nested_scales,
  `MahlerEquations.ArticleI.nested_scales_persist,
  `MahlerEquations.ArticleI.trace_recognition,
  `MahlerEquations.ArticleI.families_of_regions_printed,
  `MahlerEquations.ArticleI.packet_lemma,
  `MahlerEquations.ArticleI.rank_of_list,
  `MahlerEquations.ArticleI.three_bases,
  `MahlerEquations.ArticleI.products_of_all_but_one_prime,
  `MahlerEquations.ArticleI.compression_list,
  `MahlerEquations.ArticleI.trace_bound_attained,
  `MahlerEquations.ArticleI.specialization_from_packets,
  `MahlerEquations.ArticleI.trace_theorem_from_short_relations,
  `MahlerEquations.ArticleI.short_relations,
  `MahlerEquations.ArticleI.short_relations_of_evertse,
  `MahlerEquations.ArticleI.rational_operators_band,
  `MahlerEquations.ArticleI.prefix_estimate,
  `MahlerEquations.ArticleI.tied_valuations,
  `MahlerEquations.ArticleI.active_boxes,
  `MahlerEquations.ArticleI.no_multiple,
  `MahlerEquations.ArticleI.coefficient_window,
  `MahlerEquations.ArticleI.leading_term_detected,
  `MahlerEquations.ArticleI.rotation_of_classes,
  `MahlerEquations.ArticleI.linear_rank_at_rational_points,
  `MahlerEquations.ArticleI.one_descent_step,
  `MahlerEquations.ArticleI.lower_bound_of_pisot_salem,
  `MahlerEquations.ArticleI.polynomial_seed_measure,
  `MahlerEquations.ArticleI.small_exponent_moduli,
  `MahlerEquations.ArticleI.small_exponent_residues,
  `MahlerEquations.ArticleI.sparse_contact_printed,
  `MahlerEquations.ArticleI.sparse_contact_from_logarithms,
  `MahlerEquations.ArticleI.pairwise_coprime_bases,
  `MahlerEquations.ArticleI.periodicity_test,
  `MahlerEquations.ArticleI.uniform_contact,
  `MahlerEquations.ArticleI.valuation_weights_finite_place,
  `MahlerEquations.ArticleI.composite_base,
  `MahlerEquations.ArticleI.convex_regions,
  `MahlerEquations.ArticleI.convex_regions_functions,
  `MahlerEquations.ArticleI.first_powers_polynomial_seed,
  `MahlerEquations.ArticleI.first_powers_finite_trace,
  `MahlerEquations.ArticleI.rectangle_functions,
  `MahlerEquations.ArticleI.rectangle_values,
  `MahlerEquations.ArticleI.orbit_relation,
  `MahlerEquations.ArticleI.orbit_converse,
  `MahlerEquations.ArticleI.rotated_differences,
  `MahlerEquations.ArticleI.moved_points_one,
  `MahlerEquations.ArticleI.moved_points_complex,
  `MahlerEquations.ArticleI.moved_points_opposite,
  `MahlerEquations.ArticleI.one_base,
  `MahlerEquations.ArticleI.one_base_pascal,
  `MahlerEquations.ArticleI.first_powers_pisot_salem,
  `MahlerEquations.ArticleI.first_powers_two_directions,
  `MahlerEquations.ArticleI.first_powers_polynomial,
  `MahlerEquations.ArticleI.first_powers_trace,
  `MahlerEquations.ArticleI.first_powers_functions,
  `MahlerEquations.ArticleI.first_powers_derivatives_pisot_salem,
  `MahlerEquations.ArticleI.first_powers_derivatives_two_directions,
  `MahlerEquations.ArticleI.first_powers_derivatives_trace,
  `MahlerEquations.ArticleI.first_powers_derivatives_functions,
  `MahlerEquations.ArticleI.private_factors,
  `MahlerEquations.ArticleI.pairwise_coprime_classes,
  `MahlerEquations.ArticleI.periodic_weights,
  `MahlerEquations.ArticleI.periodic_weights_at_place,
  `MahlerEquations.ArticleI.parameter_derivatives,
  `MahlerEquations.ArticleI.joint_seeds,
  `MahlerEquations.ArticleI.orbit_criterion,
  `MahlerEquations.ArticleI.rotated_differences_several,
  `MahlerEquations.ArticleI.moved_points_two_adic,
  `MahlerEquations.ArticleI.moved_points_convergence,
  `MahlerEquations.ArticleI.moved_points_joint,
  `MahlerEquations.ArticleI.moved_points_joint_two_adic,
  `MahlerEquations.ArticleI.rank_iff_lifting,
  `MahlerEquations.ArticleI.common_place_any_field,
  `MahlerEquations.ArticleI.three_halves_contracts,
  `MahlerEquations.ArticleI.two_thirds_contracts,
  `MahlerEquations.ArticleI.small_weights,
  `MahlerEquations.ArticleI.mahler_form,
  `MahlerEquations.ArticleI.conjectureL_iff_conjectureC,
  `MahlerEquations.ArticleI.three_prime_family,
  `MahlerEquations.ArticleI.three_prime_area,
  `MahlerEquations.ArticleI.infinite_trace,
  `MahlerEquations.ArticleI.small_weights_outside,
  `MahlerEquations.ArticleI.transfer_along_orbit,
  `MahlerEquations.ArticleI.conjectureC_of_extension_of_evertse,
  `MahlerEquations.ArticleII.universal_example_euler_derivatives,
  `MahlerEquations.ArticleII.weighted_example_euler_derivatives,
  `MahlerEquations.ArticleII.zero_test,
  `MahlerEquations.ArticleII.zero_test_finite,
  `MahlerEquations.ArticleII.zero_test_solution,
  `MahlerEquations.ArticleII.zero_test_solution_unique,
  `MahlerEquations.ArticleII.unique_solution,
  `MahlerEquations.ArticleII.worked_determinant,
  `MahlerEquations.ArticleII.worked_example,
  `MahlerEquations.ArticleII.one_letter_per_label,
  `MahlerEquations.ArticleII.local_criterion,
  `MahlerEquations.ArticleII.stable_extensions,
  `MahlerEquations.ArticleII.divisor_test,
  `MahlerEquations.ArticleII.divisor_class_nonzero,
  `MahlerEquations.ArticleII.tests_iff_distinct,
  `MahlerEquations.ArticleII.independent_polynomials,
  `MahlerEquations.ArticleII.cycle_tests,
  `MahlerEquations.ArticleII.cycles_and_poles,
  `MahlerEquations.ArticleII.specialization_under_cycle_tests,
  `MahlerEquations.ArticleII.specialization_to_characteristic_zero,
  `MahlerEquations.ArticleII.finite_test_R2a,
  `MahlerEquations.ArticleII.finite_test_R2b,
  `MahlerEquations.ArticleII.finite_test_R3,
  `MahlerEquations.ArticleII.parameter_polynomials,
  `MahlerEquations.ArticleII.witt_addition_integral,
  `MahlerEquations.ArticleII.witt_subgroups,
  `MahlerEquations.ArticleII.witt_coordinates,
  `MahlerEquations.ArticleII.scalar_coordinates,
  `MahlerEquations.ArticleII.contact_in_characteristic_zero,
  `MahlerEquations.ArticleII.map_size,
  `MahlerEquations.ArticleII.finite_map,
  `MahlerEquations.ArticleII.fibre_isomorphism,
  `MahlerEquations.ArticleII.rigidity,
  `MahlerEquations.ArticleII.bounded_index,
  `MahlerEquations.ArticleII.kernels_dense,
  `MahlerEquations.ArticleII.locus_translate,
  `MahlerEquations.ArticleII.short_multiple,
  `MahlerEquations.ArticleII.heights_under_transport,
  `MahlerEquations.ArticleII.affine_elimination,
  `MahlerEquations.ArticleII.composite_labels_values,
  `MahlerEquations.ArticleII.orbits_of_one_base,
  `MahlerEquations.ArticleII.constant_family_values,
  `MahlerEquations.ArticleII.divided_differences,
  `MahlerEquations.ArticleII.constant_system_generic,
  `MahlerEquations.ArticleII.transport,
  `MahlerEquations.ArticleII.transport_at_finite_place,
  `MahlerEquations.ArticleII.joint_coordinates,
  `MahlerEquations.ArticleII.composite_labels,
  `MahlerEquations.ArticleII.composite_labels_several_indices,
  `MahlerEquations.ArticleII.composite_labels_all_powers,
  `MahlerEquations.ArticleII.separation_fails,
  `MahlerEquations.ArticleII.no_one_base_equation,
  `MahlerEquations.ArticleII.first_dependence,
  `MahlerEquations.ArticleII.longer_test_complex,
  `MahlerEquations.ArticleII.longer_test_finite,
  `MahlerEquations.ArticleII.third_equation,
  `MahlerEquations.ArticleII.uniform_depth,
  `MahlerEquations.ArticleII.algebraic_value_criterion,
  `MahlerEquations.ArticleII.total_loss,
  `MahlerEquations.ArticleII.zero_test_necessary,
  `MahlerEquations.ArticleII.zero_test_sufficient,
  `MahlerEquations.ArticleII.uniform_depth_printed,
  `MahlerEquations.ArticleII.total_loss_of_rank,
  `MahlerEquations.ArticleII.exceptional_points,
  `MahlerEquations.ArticleII.two_zero_sets,
  `MahlerEquations.ArticleII.power_map_comparison,
  `MahlerEquations.ArticleII.finite_projection,
  `MahlerEquations.ArticleII.cutting,
  `MahlerEquations.ArticleII.hilbert_upper,
  `MahlerEquations.ArticleII.hilbert_lower,
  `MahlerEquations.ArticleII.separation]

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

elab "#public_audit" : command => do
  let env ← getEnv
  -- the closure of all public names, with the reversed edges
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
    let some (.thmInfo _) := env.find? n | throwError "{n} is not a theorem"
    let as := axiomSets.filterMap fun (a, r) => if r.contains n then some a else none
    for a in as do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses the axiom {a}"
    let ls := libraries.filterMap fun (l, r) => if r.contains n then some l else none
    IO.println s!"PUBLIC {n} | {", ".intercalate (as.toList.map toString)} | {if ls.isEmpty then "Mathlib only" else ", ".intercalate ls.toList}"
  IO.println s!"PUBLIC audit: {names.length} theorems, {seen.size} constants in the closure"

end PublicAudit

#public_audit
