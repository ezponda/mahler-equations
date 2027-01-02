import Lean
import MahlerEquations.ArticleII

/-!
# Audit of Article II

This file reads the compiled project and prints one line for each declaration that it examines:

* `PUBLIC <name> | <axioms> | <published inputs> | <libraries>` for every theorem of `MahlerEquations/ArticleII/Main.lean`, `MahlerEquations/ArticleII/Results.lean`;
* `COVERED <name> | <kind> | <module> | <axioms> | <published inputs> | <libraries>` for every declaration cited in `coverage/II.tsv`.

The three lists come from the graph of constants, not from the source text: a declaration uses what its statement, its proof, or anything that these use, directly or not, names.
*Published inputs* are the two results that Article I takes from the literature, and the words after an input say how the statement shows it: as an instance argument, as an ordinary
hypothesis, or as one side of an equivalence with its own class. *Libraries* are those of `third_party/`.

The file fails to compile if a declaration is missing; if one uses an axiom other than `propext`, `Classical.choice`, `Quot.sound`; or if a module
of Article I, or of a library that only its supplement uses, is loaded.
`scripts/verify.sh` compares the lines with `verification/ArticleII.txt`. Whether a statement says what the article prints is not decided here.
-/

open Lean Elab Command

namespace ProjectAudit

/-- the files whose theorems are public -/
def publicModules : List Name := [`MahlerEquations.ArticleII.Main, `MahlerEquations.ArticleII.Results]

/-- first components of the module names that must not be loaded, and what they belong to -/
def forbidden : List (Name × String) := [(`P, "a library that only Supplement.lean imports"), (`Q, "a library that only Supplement.lean imports"), (`Statements, "a library that only Supplement.lean imports"), (`Matveev, "a library that only Supplement.lean imports"), (`CandidateI, "Article I"), (`ArticleOne, "Article I"), (`ExternalInput, "Article I")]

/-- the libraries of `third_party/`: first component of their module names, and their name here -/
def libraries : List (Name × String) :=
  [(`P, "subspace"), (`Q, "subspace"), (`Statements, "subspace"), (`Matveev, "Matveev"), (`OAI, "OpenAI")]

/-- the two published inputs of Article I: their name in the article, their statement, and the class whose only field is that statement -/
def inputs : List (String × Name × Name) :=
  [("(a)", `MahlerEquations.ArticleI.EvertseCorollary, `ExternalInput.Evertse),
   ("(b)", `MahlerEquations.ArticleI.LogarithmBound, `ExternalInput.Logarithms)]

def cited0 : Array Name := #[
  `A158.deg_bot,
  `A158.deg_eq,
  `A158.dim_eq,
  `A158.exists_isHilbPoly,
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
  `CandidateII.Bridge.HolomorphicSolution.of_pointwise,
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
  `CandidateII.Bridge.exists_holomorphicSolution,
  `CandidateII.Bridge.family_integer,
  `CandidateII.Bridge.hypertranscendental,
  `CandidateII.Bridge.log_solution,
  `CandidateII.Bridge.main_holomorphic,
  `CandidateII.Bridge.main_holomorphic_rank,
  `CandidateII.Bridge.main_ordinary,
  `CandidateII.Bridge.mixed_family,
  `CandidateII.Bridge.mixed_family_universal,
  `CandidateII.Bridge.no_differential_equation,
  `CandidateII.Bridge.nonzero_i,
  `CandidateII.Bridge.nonzero_ii,
  `CandidateII.Bridge.nonzero_last,
  `CandidateII.Bridge.r1_iff_distinct,
  `CandidateII.Bridge.r1_of_single,
  `CandidateII.Bridge.taylor_eq_fn,
  `CandidateII.Bridge.tests_iff,
  `CandidateII.Bridge.twin_example,
  `CandidateII.Bridge.twin_value,
  `CandidateII.Bridge.unique_at_parameters,
  `CandidateII.Bridge.universal_integer,
  `CandidateII.Bridge.word_bound,
  `CandidateII.Bridge.word_expansion,
  `CandidateII.Bridge.worked_adjoin,
  `CandidateII.Bridge.worked_adjoin_numbers,
  `CandidateII.Bridge.worked_holomorphic,
  `CandidateII.Joint.Cut.const_cut_actual,
  `CandidateII.Joint.Example13.example_1_3,
  `CandidateII.Joint.Example13.long_eval,
  `CandidateII.Joint.Example13.pivot_at_endpoint,
  `CandidateII.Joint.Example13.pivot_fails,
  `CandidateII.Joint.Example13.short_eval,
  `CandidateII.Joint.Example13.vertex_at_each_label,
  `CandidateII.Joint.Failing.base_complex,
  `CandidateII.Joint.Failing.base_tests,
  `CandidateII.Joint.Failing.dependent_solution,
  `CandidateII.Joint.Failing.independence_when_R1_fails,
  `CandidateII.Joint.Failing.independence_when_R2_fails,
  `CandidateII.Joint.Failing.independence_when_R3_fails,
  `CandidateII.Joint.Failing.odd_levels,
  `CandidateII.Joint.Failing.only_R1_fails,
  `CandidateII.Joint.Failing.only_R2_fails,
  `CandidateII.Joint.Failing.only_R3_fails,
  `CandidateII.Joint.Fixed.fixed_second_parameter_complex,
  `CandidateII.Joint.Fixed.fixed_second_parameter_finite,
  `CandidateII.Joint.Labels.rank_at_all_positive_powers,
  `CandidateII.Joint.Long.II166.shape,
  `CandidateII.Joint.Long.ThirdEquation.example_5_14,
  `CandidateII.Joint.Long.ThirdEquation.third_equation,
  `CandidateII.Joint.Long.ThirdEquation.third_equation_tests,
  `CandidateII.Joint.Long.corollary_5_13_complex,
  `CandidateII.Joint.Operators.V_twenty_five,
  `CandidateII.Joint.Operators.act_faithful,
  `CandidateII.Joint.Operators.polynomialEquiv_V,
  `CandidateII.Joint.Operators.polynomialEquiv_prime,
  `CandidateII.Joint.Operators.polynomials_distinct,
  `CandidateII.Joint.Operators.series_equation,
  `CandidateII.Joint.Operators.weightOperators_distinct,
  `CandidateII.Joint.Worked.functions_independent,
  `CandidateII.Joint.constant_weight_class,
  `CandidateII.Joint.constant_weight_log,
  `CandidateII.Joint.contact_in_characteristic_zero,
  `CandidateII.Joint.expand_eq_pow_iff,
  `CandidateII.Joint.finite_actual_dependence,
  `CandidateII.Joint.ghost_example,
  `CandidateII.Joint.joint_coordinates_independent,
  `CandidateII.Joint.larger_residue_field,
  `CandidateII.Joint.local_separation_fails,
  `CandidateII.Joint.no_one_base_equation,
  `CandidateII.Joint.order_empty,
  `CandidateII.Joint.reduction_at_label,
  `CandidateII.Joint.scalar_coordinates_independent,
  `CandidateII.Joint.separation_fails,
  `CandidateII.Joint.witt_coordinates_independent,
  `CandidateII.Local.Residual.R2a_finite,
  `CandidateII.Local.Residual.R2b_finite,
  `CandidateII.Local.Residual.R3_matrix,
  `CandidateII.Local.Residual.affine_finite,
  `CandidateII.Local.Residual.bound_R3,
  `CandidateII.Local.Residual.bound_affine,
  `CandidateII.Local.Residual.cleared_exists,
  `CandidateII.Local.Residual.frobenius_rank,
  `CandidateII.Local.Residual.second_side_range,
  `CandidateII.Local.Residual.space_R3,
  `CandidateII.Local.Residual.space_affine,
  `CandidateII.Local.bounded_index_dense,
  `CandidateII.Local.change_inverse,
  `CandidateII.Local.common_disc,
  `CandidateII.Local.corollary_1_1_pole,
  `CandidateII.Local.corollary_1_1_root,
  `CandidateII.Local.corollary_1_2_minus_one,
  `CandidateII.Local.corollary_1_2_multiplicity,
  `CandidateII.Local.corollary_1_2_pole,
  `CandidateII.Local.corollary_1_2_root,
  `CandidateII.Local.corollary_1_2_simple_roots,
  `CandidateII.Local.covered_iff_prime,
  `CandidateII.Local.covered_of_prime,
  `CandidateII.Local.cubic_root,
  `CandidateII.Local.cubic_simple,
  `CandidateII.Local.eventually_small,
  `CandidateII.Local.example_2_11_H2,
  `CandidateII.Local.example_2_11_H3,
  `CandidateII.Local.example_2_11_cycle_functions,
  `CandidateII.Local.example_2_11_not_distinct,
  `CandidateII.Local.example_2_5_H1,
  `CandidateII.Local.example_2_5_H3,
  `CandidateII.Local.example_2_7_pivot,
  `CandidateII.Local.example_2_7_vertex,
  `CandidateII.Local.example_2_7_weight,
  `CandidateII.Local.example_5_4_cycle,
  `CandidateII.Local.example_5_4_free,
  `CandidateII.Local.fibre_isomorphism_changed,
  `CandidateII.Local.fibre_points_each_block,
  `CandidateII.Local.finitely_many_levels,
  `CandidateII.Local.finitely_many_levels_permitted,
  `CandidateII.Local.gcd_ne_zero,
  `CandidateII.Local.greatest_order,
  `CandidateII.Local.height_of_jets,
  `CandidateII.Local.kernels_dense_each_block,
  `CandidateII.Local.lemma22_iterate,
  `CandidateII.Local.log_bound_seventh,
  `CandidateII.Local.long_is_vertex,
  `CandidateII.Local.map_size_each_block,
  `CandidateII.Local.maps_finite_changed,
  `CandidateII.Local.maps_surjective_each_block,
  `CandidateII.Local.no_zero_at_deep_levels,
  `CandidateII.Local.observation_eq,
  `CandidateII.Local.one_is_vertex,
  `CandidateII.Local.only_word,
  `CandidateII.Local.polynomial_bound,
  `CandidateII.Local.positive_row_polynomial,
  `CandidateII.Local.rigidity_of_fractions,
  `CandidateII.Local.roots_bounded_below,
  `CandidateII.Local.scalar_row_polynomial,
  `CandidateII.Local.specialization_criterion,
  `CandidateII.Local.translate_each_block,
  `CandidateII.Local.two_not_covered,
  `CandidateII.Local.vertices_at_permitted_node,
  `CandidateII.Local.wittChange_bijective,
  `CandidateII.Local.wittChange_plus,
  `CandidateII.Local.wittChange_sigma,
  `CandidateII.Local.words_face_condition,
  `CandidateII.Mixed.Label,
  `CandidateII.Mixed.PolyBounded.summable,
  `CandidateII.Mixed.Ser_chain,
  `CandidateII.Mixed.Theorem56,
  `CandidateII.Mixed.U,
  `CandidateII.Mixed.U_chain,
  `CandidateII.Mixed.algebraicIndependent_of_rows,
  `CandidateII.Mixed.back,
  `CandidateII.Mixed.constTuple_eq,
  `CandidateII.Mixed.const_actual_generic,
  `CandidateII.Mixed.const_full,
  `CandidateII.Mixed.const_reduction,
  `CandidateII.Mixed.const_witt_generic,
  `CandidateII.Mixed.const_zero_generic,
  `CandidateII.Mixed.constants_complex,
  `CandidateII.Mixed.constants_finite,
  `CandidateII.Mixed.constants_padic,
  `CandidateII.Mixed.eq_sol,
  `CandidateII.Mixed.ev_W_expand,
  `CandidateII.Mixed.independent_W,
  `CandidateII.Mixed.integral_divided_differences,
  `CandidateII.Mixed.integral_sol,
  `CandidateII.Mixed.label_mul,
  `CandidateII.Mixed.letters_newton,
  `CandidateII.Mixed.mixed_weights_complex,
  `CandidateII.Mixed.mixed_weights_finite,
  `CandidateII.Mixed.newton_diag_ne_zero,
  `CandidateII.Mixed.polyBounded_W]

def cited1 : Array Name := #[
  `CandidateII.Mixed.terminal_column,
  `CandidateII.Mixed.tower_closed,
  `CandidateII.Mixed.transport_complex,
  `CandidateII.Mixed.transport_finite,
  `CandidateII.Mixed.wImage,
  `CandidateII.Mixed.wImage_independent,
  `CandidateII.Opening.cube_determinant,
  `CandidateII.Opening.dilates_mem,
  `CandidateII.Opening.etale_example,
  `CandidateII.Opening.euler_congruence,
  `CandidateII.Opening.general_equation,
  `CandidateII.Opening.line_dimension,
  `CandidateII.Opening.worked_determinant,
  `CandidateII.Opening.worked_functions_and_values,
  `CandidateII.Opening.worked_recover,
  `CandidateII.Opening.worked_two_steps,
  `CandidateII.Principal.main_theorem_rank,
  `CandidateII.Zeros.ForbiddenPair.bound,
  `CandidateII.Zeros.both_transcendental,
  `CandidateII.Zeros.candidate,
  `CandidateII.Zeros.corollary_6_3,
  `CandidateII.Zeros.corollary_6_4,
  `CandidateII.Zeros.deep_independence,
  `CandidateII.Zeros.exA_good,
  `CandidateII.Zeros.exA_red,
  `CandidateII.Zeros.exB_good,
  `CandidateII.Zeros.exB_red,
  `CandidateII.Zeros.exB_zero_iff,
  `CandidateII.Zeros.exceptional_jets,
  `CandidateII.Zeros.exceptional_points_locallyFinite,
  `CandidateII.Zeros.exceptional_values,
  `CandidateII.Zeros.exists_bound,
  `CandidateII.Zeros.exists_formula_6_1,
  `CandidateII.Zeros.exists_solution,
  `CandidateII.Zeros.extra_cases,
  `CandidateII.Zeros.extra_letters_independent,
  `CandidateII.Zeros.failure_at_zero,
  `CandidateII.Zeros.forbidden_iff,
  `CandidateII.Zeros.formula_6_1,
  `CandidateII.Zeros.hasSum_loss,
  `CandidateII.Zeros.independent_iff,
  `CandidateII.Zeros.jet_rank_after_depth,
  `CandidateII.Zeros.main_in_setting,
  `CandidateII.Zeros.mem_exceptional_iff_rank,
  `CandidateII.Zeros.openingData_tests,
  `CandidateII.Zeros.order_example,
  `CandidateII.Zeros.pairsToTest_finite,
  `CandidateII.Zeros.pivot_iff_even,
  `CandidateII.Zeros.printedDepth_exists,
  `CandidateII.Zeros.proposition_6_5,
  `CandidateII.Zeros.rank_after_depth,
  `CandidateII.Zeros.ratioDen_eq,
  `CandidateII.Zeros.ratio_unique,
  `CandidateII.Zeros.recursive_bound,
  `CandidateII.Zeros.solution_eq_fn,
  `CandidateII.Zeros.solution_unique,
  `CandidateII.Zeros.uniform_depth,
  `CandidateII.Zeros.zero_test,
  `CandidateII.Zeros.zero_test_finite,
  `II105.independentOfPivot,
  `II105.jetCoeffDiagonal,
  `II105.jetCoeffSupport,
  `II105.leibnizRows,
  `II106.Data,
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
  `II107.rowIdentity,
  `II107.wittSubgroup,
  `II108.arithmetic43,
  `II108.buildPrinted,
  `II108.certify,
  `II108.coefficients,
  `II108.contactTower,
  `II108.fullRank,
  `II108.logPoly,
  `II108.model,
  `II108.paths,
  `II108.sizePoly,
  `II109.height,
  `II117.arithmetic,
  `II118.ghost,
  `II118.lift,
  `II118.reducedShift,
  `II118.seriesGhost,
  `II118.seriesLift,
  `II118.truncCoeff,
  `II119.ker,
  `II119.onto,
  `II120.lemma31,
  `II121.add,
  `II121.polyAdd,
  `II121.polyRow,
  `II121.reduced,
  `II121.row,
  `II121.shift,
  `II129.decomposition,
  `II130.linear,
  `II150.batchContact,
  `II150.returnOrder,
  `II151.budget,
  `II151.logBound,
  `II151.normalize,
  `II151.primitive,
  `II153.Grid.dimension,
  `II153.Grid.lengthBound,
  `II153.child,
  `II153.countSites,
  `II153.logPull,
  `II153.reach,
  `II154.crt,
  `II154.euler,
  `II154.rank,
  `II155.Action.fixed,
  `II155.Setup.fixed,
  `II155.setup,
  `II157.column,
  `II157.invertibleX,
  `II157.recover,
  `II157.reduction,
  `II159.chain,
  `II159.coeff_diff,
  `II159.diag,
  `II159.diff_expand,
  `II159.equations,
  `II159.expanded,
  `II161.systemFinite,
  `II164.advance_add,
  `II164.liftBottom,
  `II164.liftDensity,
  `II164.liftKernel,
  `II164.moore,
  `II164.rootBasis,
  `II166.shape,
  `II166.subC,
  `II168.addRel,
  `II168.mixSol,
  `II168.nested,
  `II169.generic,
  `II172.prop25,
  `II174.Orbit.curve,
  `II174.fullK3,
  `II174.lemma22,
  `II174.printed21,
  `II175.Distinct,
  `II175.Free,
  `II175.H1,
  `II175.H2,
  `II175.H3,
  `II175.Level,
  `II175.Pattern,
  `II175.Period,
  `II175.Periodic,
  `II175.Tower,
  `II175.aboveLevel,
  `II175.cor29204,
  `II175.cyc,
  `II175.cycleOrder,
  `II175.finiteCycles,
  `II175.h1,
  `II175.h2,
  `II175.h3,
  `II175.levelDown,
  `II175.levelUp,
  `II175.periodicLift,
  `II175.prop28,
  `II175.singleCycles,
  `II176.prop23,
  `II177.cor11204,
  `II177.cor12204,
  `II177.easyMany,
  `II177.easyOne,
  `II177.evaluated204,
  `II178.allowed,
  `II178.collision204,
  `II178.coordinates204,
  `II178.easy,
  `II178.easy13,
  `II178.identities,
  `II178.numbers204,
  `II178.printedIdeal204,
  `II180.compare_at_scale,
  `II180.criterion,
  `II180.finiteGap,
  `II180.leading,
  `II181.build,
  `II181.rowIdentity,
  `II183.cor51204,
  `II183.finiteLift204,
  `II184.scalarCase204,
  `II185.cor52204,
  `II187.separation,
  `II193.enough]

def cited2 : Array Name := #[
  `II198.example54,
  `II204.finite204,
  `II204.main204,
  `II208.lemma43,
  `II211.lemma42,
  `II216.example210,
  `II218.control26,
  `II218.example26,
  `II218.soluble,
  `II218.tests24,
  `II218.tests26,
  `II221.remark56,
  `II222.necessary,
  `II222.sufficient,
  `II226.loss,
  `II226.safe,
  `II229.minimum,
  `II230.direct,
  `II230.valueOnly,
  `II246.torsion,
  `II252.notPer,
  `II252.perPow,
  `II258.tests53,
  `II261.germs,
  `II261.values,
  `II271.orbit,
  `StableII.cutHT,
  `StableII.cutHTReal,
  `StableII.projection]

/-- the declarations cited in the coverage table -/
def cited : Array Name := cited0 ++ cited1 ++ cited2


def used (c : ConstantInfo) : Array Name :=
  let t := c.type.getUsedConstants
  let t := match c.value? (allowOpaque := true) with | some v => t ++ v.getUsedConstants | none => t
  match c with
  | .inductInfo i => t ++ i.ctors.toArray
  | .ctorInfo i => t.push i.induct
  | .recInfo i => t ++ i.all.toArray
  | _ => t

/-- how the binders of a statement show an input -/
partial def shown (statement cls : Name) : Expr → Option String
  | .forallE _ d b bi =>
    if d.getAppFn.isConstOf cls && bi.isInstImplicit then some "as an instance argument"
    else if d.getAppFn.isConstOf statement then some "as a hypothesis"
    else shown statement cls b
  | .app (.app (.const ``Iff _) a) b =>
    if (a.isConstOf statement && b.isConstOf cls) then some "as one side of an equivalence" else none
  | _ => none

elab "#project_audit" : command => do
  let env ← getEnv
  let modules := env.header.moduleNames
  for m in modules do
    for (r, what) in forbidden do
      if m.getRoot == r then throwError "the module {m} is loaded: it belongs to {what}"
  let moduleOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => modules[i.toNat]!
  -- every theorem of the public files
  let mut names : Array Name := #[]
  for (n, c) in env.constants.map₁.toList do
    if let .thmInfo _ := c then
      if let some m := moduleOf n then
        if publicModules.contains m && !n.isInternalDetail && !isPrivateName n then names := names.push n
  names := names.qsort fun a b => a.toString < b.toString
  for n in cited do unless env.contains n do throwError "{n} is cited in the coverage table and does not exist"
  -- their closure, with the reversed edges
  let mut todo := names ++ cited
  let mut seen : NameSet := {}
  let mut back : Std.HashMap Name (Array Name) := {}
  let mut axs : Array Name := #[]
  let mut ofLibrary : Std.HashMap String (Array Name) := {}
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing constant {n}"
    if let .axiomInfo _ := c then axs := axs.push n
    if let some m := moduleOf n then
      if let some (_, l) := libraries.find? (·.1 == m.getRoot) then ofLibrary := ofLibrary.alter l fun a => some ((a.getD #[]).push n)
    for m in used c do
      back := back.alter m fun a => some ((a.getD #[]).push n)
      unless seen.contains m do todo := todo.push m
  -- everything that reaches one of the given constants
  let above := fun (start : Array Name) => Id.run do
    let mut r : NameSet := {}
    let mut stack := start
    while h : 0 < stack.size do
      let n := stack[stack.size - 1]
      stack := stack.pop
      if r.contains n then continue
      r := r.insert n
      for m in back.getD n #[] do
        unless r.contains m do stack := stack.push m
    return r
  let axiomSets := (axs.qsort Name.lt).map fun a => (a, above #[a])
  let inputSets := inputs.map fun (l, s, c) => (l, s, c, above #[s])
  let librarySets := ["subspace", "Matveev", "OpenAI"].map fun l => (l, above (ofLibrary.getD l #[]))
  let line := fun (n : Name) => do
    let some c := env.find? n | throwError "missing constant {n}"
    let as := axiomSets.filterMap fun (a, r) => if r.contains n then some a else none
    for a in as do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses the axiom {a}"
    let mut ls : List String := []
    for (l, s, cls, r) in inputSets do
      if r.contains n then
        match shown s cls c.type with
        | some how => ls := ls ++ [s!"{l} {how}"]
        | none => if c matches .thmInfo _ then throwError "{n} uses input {l} and its statement does not show it" else ls := ls ++ [l]
    let libs := librarySets.filterMap fun (l, r) => if r.contains n then some l else none
    let show' := fun (x : List String) => if x.isEmpty then "none" else ", ".intercalate x
    let kind := match c with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .inductInfo _ => "structure" | _ => "other"
    return (kind, s!"{show' (as.toList.map toString)} | {show' ls} | {show' libs}")
  for n in names do IO.println s!"PUBLIC {n} | {(← line n).2}"
  for n in cited do
    let (kind, l) ← line n
    IO.println s!"COVERED {n} | {kind} | {(moduleOf n).getD .anonymous} | {l}"
  IO.println s!"TOTAL {names.size} public theorems, {cited.size} declarations cited in the coverage table, {seen.size} constants in their closure"

end ProjectAudit

#project_audit
