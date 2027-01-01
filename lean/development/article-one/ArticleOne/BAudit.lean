import ArticleOne.BFidelity
import ArticleOne.BConclusion
import ArticleOne.BIndependent
import ArticleOne.BForced
import ArticleOne.BCharges
import ArticleOne.BMean
import ArticleOne.BAllZeros
import ArticleOne.BConstruct
import ArticleOne.BReduceCoeff
import ArticleOne.BAuxiliary
import ArticleOne.BJoint
import ArticleOne.BPigeon
import ArticleOne.BPreimage
import ArticleOne.BCard
import ArticleOne.BNumerator
import ArticleOne.BDenominator
import ArticleOne.BCommonMod
import ArticleOne.BBandBasis
import ArticleOne.BRecurrence
import ArticleOne.BBlocks
import ArticleOne.BReconstruct
import ArticleOne.BLeading
import ArticleOne.BSimultaneous
import ArticleOne.BCommonOrder
import ArticleOne.BSplitOrder
import ArticleOne.BTurn
import ArticleOne.BGroup
import ArticleOne.BApply
import ArticleOne.BContact
import ArticleOne.BFunction
import ArticleOne.BRank
import ArticleOne.BIntegral
import ArticleOne.BZero
import ArticleOne.BStep
import ArticleOne.BBand
import ArticleOne.BDiff
open I6B
open Lean in
run_cmd do
  let names := (← getEnv).header.moduleNames
  IO.FS.writeFile "transitivas.txt" (String.intercalate "\n" (names.toList.map toString))

open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``formula_B, ``article_I_B, ``corollary_13_1, ``valuation_spec, ``common_masks, ``weight_rank_formula, ``corollary_1_1, ``monomials_all, ``all_prime_monomials, ``empty_list_B, ``repeated_B, ``aff_independent, ``normalized_independent, ``independent_values, ``rank_ideal, ``affines_eq, ``theorem_B, ``test_size, ``cutoff_size, ``bill_size, ``impossible, ``integral_independent, ``envelope, ``two_means, ``finite_budget, ``forced, ``atPoint_bound, ``log_envelope, ``test_sum, ``test_integral, ``int_norm, ``shift_analytic, ``jensen_lower, ``preimage_sum, ``root_lower, ``kernel_mean, ``decompose_index, ``cut_exact, ``periodic_sum, ``tail_bound, ``major_bound, ``major_mean, ``scale_fit, ``effective, ``band_data, ``all_zeros, ``joint_split, ``output_mem, ``row_action, ``multiple_action, ``encode_integer, ``output_cost, ``construct, ``choose_loss, ``local_cost, ``strict_count, ``integer_relation, ``lattice_exists, ``Lattice.box_card, ``Lattice.clear_power, ``reduced_eq, ``reduced_bound, ``input_card, ``output_card, ``multiple_degree, ``joint_degree, ``auxiliary, ``lift_sum, ``band_values, ``residue_eval, ``residue_short, ``joint_eq, ``joint_zeros, ``fiber_multiple, ``multiple_inj, ``multiple_zero, ``collision, ``affine_inj, ``affine_nonzero, ``roots_card, ``root_test, ``root_disc, ``q_nonzero, ``product_injective, ``affine_fibers, ``val_dil, ``inner_lower, ``band_upper, ``lift_small, ``sampled_lift, ``thresholds, ``band_denominator, ``numerator, ``band_numerator, ``sample_test, ``sample_independent, ``square_minor, ``det_small, ``clear_matrix, ``common_denominator, ``Weight.dilate_seq, ``cap_bound, ``normal_dil, ``exact_remainder, ``band_presentation, ``chain_reduce, ``reduce_band, ``band_basis, ``high_diff, ``delta_zero, ``chain_same, ``chain_kill, ``recurrence, ``simultaneous_period, ``Elim.contact13B, ``allModuli, ``integral_basis, ``periodic_specializes, ``common_step, ``line_diff, ``lift_independent, ``band_span, ``functional_K, ``functional_B, ``functional, ``class_zero, ``test13A, ``I6B.gradient, ``detected, ``top_section, ``one_base, ``rotations, ``Elim.rotated_split, ``basis_change, ``Elim.group_bound, ``Elim.group_eval, ``Elim.turnTable_spec, ``Elim.bounded_kernel, ``Elim.prepared, ``Elim.simultaneous, ``Elim.split_order, ``Elim.single_common, ``order_rotate, ``order_clear, ``smaller_copies, ``rotate_period, ``rotate_less, ``smaller, ``one_rep, ``single_order, ``empty_list, ``extract_independent, ``split_series,
    ``sect_mul, ``sect_bound, ``clear_period, ``free_iff]
  let mut edges := #[]
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if seen.contains x then continue
    seen := seen.insert x
    if let some ci := env.find? x then
      for y in ci.getUsedConstantsAsSet do
        if (`I6B).isPrefixOf y then
          edges := edges.push s!"{x}\t{y}"
          todo := y :: todo
  IO.FS.writeFile "declaraciones.tsv" (String.intercalate "\n" edges.toList)
