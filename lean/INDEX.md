# From the articles to Lean

The printed statements in their order, each with its Lean theorems. The second column links to the Lean statement, the fourth to the proof in `development/`. Names are given without the prefix `MahlerEquations.ArticleI.` or `MahlerEquations.ArticleII.`; a second name after `=` has the printed number. A theorem of `Main.lean` has its statement written out. The theorems of `Results.lean` are names for theorems of `development/`: the fourth link leads to the full statement and its proof.

**Uses**: the published inputs of Article I, (a) Evertse and (b) linear forms in logarithms, that the theorem has as arguments; for Article II, the OpenAI library. "none": only Mathlib and this project. `TRUST.md` explains it, and `COVERAGE.md` says how each formal statement compares with the printed one.

# Article I

## I.1. Abstract and introduction

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Conjecture C.** Rank preservation | [`rank_upper_bound`](MahlerEquations/ArticleI/Results.lean#L155) | the inequality stated after Conjecture C; the conjecture itself is open | [`rank_le`](development/extensions/CandidateI/Values/ConjectureBound.lean#L221) | none |
|  | [`rank_upper_bound_at_place`](MahlerEquations/ArticleI/Results.lean#L158) | the same inequality at every contracting place | [`rank_le_at_place`](development/extensions/CandidateI/Values/ConjectureBound.lean#L128) | none |
|  | [`conjectureC_iff_independent_basis`](MahlerEquations/ArticleI/Results.lean#L161) | Conjecture C holds exactly when the values of every basis of classes are independent | [`conjectureC_iff_independent`](development/extensions/CandidateI/Values/ConjectureBound.lean#L276) | none |
| **Theorem A.** Rank preservation at algebraic points | [`rank_preservation`](MahlerEquations/ArticleI/Main.lean#L278) = `theorem_A` | (1), (2), (3) | [`theorem_A`](development/extensions/CandidateI/Principal.lean#L262) | (a) and (b); case (1) neither |
|  | [`rank_preservation_case_one`](MahlerEquations/ArticleI/Main.lean#L324) = `theorem_A_1` | (1) | [`theorem_A_1`](development/extensions/CandidateI/Direct.lean#L246) | none |
|  | [`rank_preservation_case_two`](MahlerEquations/ArticleI/Main.lean#L345) = `theorem_A_2` | (2) | [`theorem_A_2`](development/extensions/CandidateI/Direct.lean#L270) | (a) |
|  | [`rank_preservation_case_three`](MahlerEquations/ArticleI/Main.lean#L366) = `theorem_A_3` | (3) | [`theorem_A_3`](development/extensions/CandidateI/Direct.lean#L294) | (b) |
|  | [`rank_preservation_two_directions`](MahlerEquations/ArticleI/Results.lean#L202) | (1): case (1), in the complex embedding | [`complexVarying`](development/extensions/CandidateI/Directions.lean#L263) | none |
|  | [`rank_preservation_two_directions_at_place`](MahlerEquations/ArticleI/Results.lean#L205) | (1): case (1), at every contracting place | [`atPlaceVarying`](development/extensions/CandidateI/Directions.lean#L242) | none |
|  | [`rank_preservation_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L208) | (2): case (2) | [`atPowerCondition`](development/article-one/ArticleOne/I6bA2Marked.lean#L80) | (a) |
|  | [`rank_preservation_polynomial`](MahlerEquations/ArticleI/Results.lean#L211) | (3): case (3), in the complex embedding | [`thirdVarying`](development/article-one/StableI/Closures.lean#L92) | (b) |
|  | [`rank_preservation_polynomial_at_place`](MahlerEquations/ArticleI/Results.lean#L214) | (3): case (3), at every contracting place | [`thirdAtPlaceVarying`](development/extensions/CandidateI/SparsePlaceRank.lean#L181) | (b) |
|  | [`pisot_salem_integer_reciprocal`](MahlerEquations/ArticleI/Results.lean#L217) | (2): rank and ideal at the points 1/b | [`atIntegerReciprocal`](development/article-one/ArticleOne/I6bA2Examples.lean#L122) | (a) |
|  | [`pisot_salem_sqrt_two`](MahlerEquations/ArticleI/Results.lean#L220) | (2): rank and ideal at the point 1/√2 | [`atSqrtTwoReciprocal`](development/article-one/ArticleOne/I6bA2Examples.lean#L145) | (a) |
|  | [`rank_preservation_of_inputs`](MahlerEquations/ArticleI/PublishedInputs.lean#L33) | (1), (2), (3) | the same theorem, with the argument | (a) and (b) |
|  | [`rank_preservation_case_two_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L123) | with the published input as a hypothesis | the same theorem, with the argument | (a) |
|  | [`rank_preservation_case_three_of_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L128) | with the published input as a hypothesis | the same theorem, with the argument | (b) |
| **Theorem B.** Rank for valuation weights | [`valuation_weights_rank_and_ideal`](MahlerEquations/ArticleI/Main.lean#L391) = `theorem_B` | the whole statement | [`theorem_B`](development/extensions/CandidateI/Principal.lean#L331) | none |
| **Corollary 1.1.** Weighted valuations | [`valuation_polynomials_rank`](MahlerEquations/ArticleI/Main.lean#L409) = `corollary_1_1` | the formula for the rank | [`corollary_1_1`](development/extensions/CandidateI/Principal.lean#L359) | none |
|  | [`valuation_monomials_algebraicIndependent`](MahlerEquations/ArticleI/Main.lean#L421) = `corollary_1_1_monomials` | the last sentence, for all primes together | [`corollary_1_1_monomials`](development/extensions/CandidateI/Principal.lean#L371) | none |
| **Corollary 1.2.** Lambert sums with restricted prime factors | [`smooth_lambert_sums_algebraicIndependent`](MahlerEquations/ArticleI/Main.lean#L430) = `corollary_1_2` | all sentences except the last | [`corollary_1_2`](development/extensions/CandidateI/Principal.lean#L380) | none |
|  | [`smooth_lambert_sums_one_half`](MahlerEquations/ArticleI/Main.lean#L438) = `corollary_1_2_half` | the last sentence, at 1/2 | [`corollary_1_2_half`](development/extensions/CandidateI/Principal.lean#L388) | none |
| **Corollary 1.3.** Infinite prime sets | [`infinite_prime_sets`](MahlerEquations/ArticleI/Main.lean#L459) = `corollary_1_3` | all assertions, for one set of primes | [`corollary_1_3`](development/extensions/CandidateI/InfinitePrimes.lean#L33) | (a) and (b) |
|  | [`ordered_factorizations_of_any_set`](MahlerEquations/ArticleI/Results.lean#L191) | on the formal statement: for any set S of primes the coefficient of z^n in G_S is the number of ordered factorizations of n into primes of S | [`ordered_count`](development/extensions/CandidateI/InfinitePrimes/Counts.lean#L18) | none |
|  | [`restricted_lambert_sum_of_any_set`](MahlerEquations/ArticleI/Results.lean#L194) | on the formal statement: for any set S of primes T_S(z) is the sum of z^d/(1-z^d) over the positive integers d with all prime factors in S | [`hasSum_lambert`](development/extensions/CandidateI/InfinitePrimes/Lambert.lean#L46) | none |
|  | [`prime_set_values_converge`](MahlerEquations/ArticleI/Results.lean#L197) | on the formal statement: the series of G_S(z) and T_S(z) converge absolutely for /z/ < 1 | [`converges`](development/extensions/CandidateI/InfinitePrimes/Counts.lean#L140) | none |
|  | [`infinite_prime_sets_of_inputs`](MahlerEquations/ArticleI/PublishedInputs.lean#L133) | with the published inputs as hypotheses | the same theorem, with the argument | (a) and (b) |

## I.2. Operator classes and the rank theorem

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem 2.1.** Rank of a list of rational operators | [`symbols_functional_rank`](MahlerEquations/ArticleI/Main.lean#L520) = `theorem_2_1_a` | (a) | [`theorem_2_1_a`](development/extensions/CandidateI/Principal.lean#L428) | none |
|  | [`symbols_values_of_pisot_salem`](MahlerEquations/ArticleI/Main.lean#L538) = `theorem_2_1_b` | (b) | [`theorem_2_1_b`](development/extensions/CandidateI/Principal.lean#L446) | (a) |
|  | [`symbols_values_at_common_place`](MahlerEquations/ArticleI/Main.lean#L557) = `theorem_2_1_c` | (c) | [`theorem_2_1_c`](development/extensions/CandidateI/Principal.lean#L466) | (a) |
|  | [`exists_realization_of_embed`](MahlerEquations/ArticleI/Results.lean#L268) | the embeddings of Theorem 2.1 (c) exist, with the given one at the initial place | [`exists_realization_of_embed`](development/extensions/CandidateI/Direct.lean#L112) | none |
|  | [`symbols_values_of_pisot_salem_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L38) | (b) | the same theorem, with the argument | (a) |
|  | [`symbols_values_at_common_place_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L44) | (c) | the same theorem, with the argument | (a) |
| **Remark 2.2.** The case of a unique contracting place | [`further_places_criterion`](MahlerEquations/ArticleI/Results.lean#L262) | the first sentence | [`singleplace`](development/extensions/CandidateI/Printed/Mark.lean#L159) | none |
|  | [`further_places`](MahlerEquations/ArticleI/Results.lean#L265) | the last sentence | [`singleplace_further`](development/extensions/CandidateI/Printed/Mark.lean#L201) | none |
| **Corollary 2.3.** Scalar equations | [`scalar_values_at_place`](MahlerEquations/ArticleI/Results.lean#L223) | the values, with two exponent directions | [`scalarAtPlace`](development/extensions/CandidateI/Places.lean#L98) | none |
|  | [`scalar_rational_iff`](MahlerEquations/ArticleI/Results.lean#L232) | when the solution is rational | [`scalarRational`](development/article-one-base/Exact/Divisibility.lean#L55) | none |
|  | [`scalar_functional_transcendental`](MahlerEquations/ArticleI/Results.lean#L235) | otherwise it is transcendental over K(z) | [`scalarFunctionalTranscendental`](development/article-one/ArticleOne/I4BasePrimitiveScalar.lean#L76) | none |
|  | [`scalar_values_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L226) | the values at a point with (PS) | [`scalar_marked`](development/extensions/CandidateI/PlaceCompositions.lean#L204) | (a) |
|  | [`scalar_values_polynomial`](MahlerEquations/ArticleI/Results.lean#L229) | the values for a polynomial right-hand side, at every contracting place | [`scalar_polynomial`](development/extensions/CandidateI/PlaceCompositions.lean#L189) | (b) |
| **Lemma 2.4.** Affine elimination | [`affine_elimination`](MahlerEquations/ArticleI/Results.lean#L238) = `lemma_2_4` | the whole statement | [`affine_elimination`](development/common/Common/Degree.lean#L128) | none |
| **Corollary 2.5.** Lifting without an increase in degree | [`lifting_without_degree_increase`](MahlerEquations/ArticleI/Results.lean#L241) = `corollary_2_5` | the whole statement | [`liftdegree_cases`](development/extensions/CandidateI/Thin/ConsPrinted.lean#L42) | (a) and (b) |
| **Corollary 2.6.** Homogeneous lifting | [`homogeneous_lifting`](MahlerEquations/ArticleI/Results.lean#L244) = `corollary_2_6` | the whole statement | [`homlift_cases`](development/extensions/CandidateI/Thin/ConsPrinted.lean#L56) | (a) and (b) |
| **Corollary 2.7.** Rank of derivatives | [`euler_derivatives_rank_and_ideal`](MahlerEquations/ArticleI/Results.lean#L247) | Euler derivatives | [`eulerRankIdeal`](development/article-one/ArticleOne/I4BaseJetsR4.lean#L45) | (a) |
|  | [`ordinary_derivatives_rank`](MahlerEquations/ArticleI/Results.lean#L250) | ordinary derivatives | [`ordinaryRankGenerators`](development/article-one/ArticleOne/I4BaseJetsR4.lean#L94) | (a) |
|  | [`euler_derivatives_polynomial`](MahlerEquations/ArticleI/Results.lean#L253) | last sentence, Euler derivatives when only the iota-coordinate occurs | [`euler`](development/article-one/ArticleOne/Endpoints.lean#L31) | (b) |
|  | [`ordinary_derivatives_polynomial`](MahlerEquations/ArticleI/Results.lean#L256) | last sentence, ordinary derivatives when only the iota-coordinate occurs | [`ordinary`](development/article-one/ArticleOne/Endpoints.lean#L35) | (b) |
| **Theorem 2.8.** Two-prime face criterion | [`symbols_values_of_two_prime_faces`](MahlerEquations/ArticleI/Main.lean#L582) = `theorem_2_8` | (i), (ii), (iii) | [`theorem_2_8`](development/extensions/CandidateI/Principal.lean#L499) | none |
|  | [`face_criterion`](MahlerEquations/ArticleI/Results.lean#L259) | (i), (ii), (iii): whole, in the notation of the section | [`face_printed`](development/extensions/CandidateI/FacePrinted.lean#L206) | none |
| **Remark 2.9.** Coprime bases in condition (i) | [`coprime_bases_values`](MahlerEquations/ArticleI/Results.lean#L271) | at every contracting place | [`coprime_bases`](development/extensions/CandidateI/Printed/CoprimeBases.lean#L32) | none |
|  | [`coprime_bases_values_complex`](MahlerEquations/ArticleI/Results.lean#L274) | at the given complex place | [`coprime_bases_complex`](development/extensions/CandidateI/Printed/CoprimeBases.lean#L71) | none |

## I.3. Normal form and coefficient bounds

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 3.1.** Uniqueness of the seed expansion | [`exists_symbols`](MahlerEquations/ArticleI/Main.lean#L503) = `symbols_of_list` | the existence assertion, for a list over a common set of primes | [`symbols_of_list`](development/extensions/CandidateI/Principal.lean#L407) | none |
|  | [`seed_lemma`](MahlerEquations/ArticleI/Results.lean#L297) = `lemma_3_1` | the whole statement | [`seed_lemma`](development/extensions/CandidateI/Printed/Seeds.lean#L250) | none |
|  | [`seed_expansion_unique`](MahlerEquations/ArticleI/Results.lean#L282) | the first assertion, uniqueness | [`action_injective`](development/article-one/ArticleOne/I4BasePrimitiveSeeds.lean#L93) | none |
|  | [`seed_expansion_criterion`](MahlerEquations/ArticleI/Results.lean#L288) | the third assertion, the criterion | [`seed_criterion`](development/extensions/CandidateI/Printed/Seeds.lean#L185) | none |
|  | [`seed_expansion_exists`](MahlerEquations/ArticleI/Results.lean#L291) | the second assertion, existence | [`seed_existence`](development/extensions/CandidateI/Printed/Seeds.lean#L171) | none |
| **Lemma 3.2.** Rationality criterion | [`rational_operator_criterion`](MahlerEquations/ArticleI/Results.lean#L294) = `lemma_3_2` | the whole statement | [`ratcriterion`](development/extensions/CandidateI/Printed/Seeds.lean#L313) | none |
| **Lemma 3.3.** Minimal sums | [`minimal_sums`](MahlerEquations/ArticleI/Results.lean#L285) = `lemma_3_3` | minimal sums; from input (a) | [`minimal`](development/article-one/ArticleOne/Subspace103.lean#L7) | (a) |

## I.4. Gaps and the product formula

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 4.1.** A Taylor gap at several places | [`product_formula_gap`](MahlerEquations/ArticleI/Results.lean#L308) = `lemma_4_1_2` | (2) | [`gaplemma_two`](development/extensions/CandidateI/Thin/ArithGap.lean#L221) | none |
|  | [`taylor_gap`](MahlerEquations/ArticleI/Results.lean#L302) | (1): at any place | [`gaplemma_one`](development/extensions/CandidateI/Thin/ArithGap.lean#L149) | none |
|  | [`taylor_gap_ultrametric`](MahlerEquations/ArticleI/Results.lean#L305) | (1): at a finite place, with the printed constant | [`gaplemma_one_ultra`](development/extensions/CandidateI/Thin/ArithGap.lean#L166) | none |

## I.5. Order of contact for a fixed list

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem 5.1.** Order of contact | [`zero_estimate_of_fixed_list`](MahlerEquations/ArticleI/Main.lean#L608) = `theorem_5_1` | the whole statement | [`theorem_5_1`](development/extensions/CandidateI/Principal.lean#L526) | none |
|  | [`order_of_contact`](MahlerEquations/ArticleI/Results.lean#L313) | whole, with the proof of the article | [`fixedorderByGrlexMinors`](development/article-one/ArticleOne/I4ContactoFixedOrderByGrlex.lean#L78) | none |
| **Proposition 5.2.** The subspace fixed by rotations | [`order_of_contact_fixed_space`](MahlerEquations/ArticleI/Results.lean#L316) = `proposition_5_2` | the whole statement | [`fixedspace_printed`](development/extensions/CandidateI/BridgeFixed.lean#L35) | none |
| **Lemma 5.3.** Detection near an extreme ray | [`edge_detection`](MahlerEquations/ArticleI/Results.lean#L346) = `lemma_5_3` | the whole statement | [`edge_detection`](development/extensions/CandidateI/Printed/EdgeRay.lean#L84) | none |
| **Lemma 5.4.** Reading a rational increment | [`pole_check`](MahlerEquations/ArticleI/Results.lean#L349) = `lemma_5_4` | the whole statement | [`pole_check`](development/extensions/CandidateI/Printed/PoleTest.lean#L117) | none |
| **Lemma 5.5.** Increments at positive slope | [`increment_tests`](MahlerEquations/ArticleI/Results.lean#L322) = `lemma_5_5` | the whole statement | [`increments`](development/extensions/CandidateI/Trace/Slopes.lean#L211) | none |
| **Lemma 5.6.** One elimination step | [`one_elimination_step`](MahlerEquations/ArticleI/Results.lean#L325) = `lemma_5_6` | the whole statement | [`one_step`](development/extensions/CandidateI/Trace/OneStep.lean#L600) | none |
|  | [`one_elimination_step_zero_slope`](MahlerEquations/ArticleI/Results.lean#L319) | slope zero | [`zeroSlope`](development/extensions/CandidateI/ZeroSlope.lean#L295) | none |
|  | [`identity_excluding_invariance`](MahlerEquations/ArticleI/Results.lean#L328) | a step of the proof | [`excluding_invariance_printed`](development/extensions/CandidateI/Trace/Invariance.lean#L265) | none |
| **Lemma 5.7.** Stabilization of unions of subspaces | [`unions_of_subspaces_stabilize`](MahlerEquations/ArticleI/Results.lean#L331) | the first sentence | [`unions_stabilize`](development/extensions/CandidateI/Printed/Subspaces.lean#L71) | none |
|  | [`unions_of_subspaces_unique`](MahlerEquations/ArticleI/Results.lean#L334) | the second sentence | [`unique_irredundant`](development/extensions/CandidateI/Printed/Subspaces.lean#L118) | none |
| **Lemma 5.8.** Independent rotations | [`rotated_copies`](MahlerEquations/ArticleI/Results.lean#L337) = `lemma_5_8` | the whole statement | [`rotated_copies_inside`](development/extensions/CandidateI/Printed/RotationInvariants.lean#L568) | none |
| **Lemma 5.9.** Simultaneous elimination | [`simultaneous_elimination`](MahlerEquations/ArticleI/Results.lean#L340) = `lemma_5_9` | the whole statement | [`simultaneous_elimination`](development/extensions/CandidateI/Printed/Elimination.lean#L174) | none |
| **Lemma 5.10.** Elimination after rotation | [`elimination_after_rotation`](MahlerEquations/ArticleI/Results.lean#L343) = `lemma_5_10` | the whole statement | [`elimination_after_rotation`](development/extensions/CandidateI/Printed/Rotation.lean#L317) | none |

## I.6. From a gap to a bound at one place

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 6.1.** Short multiples | [`short_multiples`](MahlerEquations/ArticleI/Results.lean#L366) = `lemma_6_1` | the whole statement | [`short_multiples`](development/extensions/CandidateI/Printed/ShortMultiples.lean#L126) | none |
| **Lemma 6.2.** Specialization from separated shifts | [`transfer_to_polynomials`](MahlerEquations/ArticleI/Results.lean#L357) = `lemma_6_2` | the whole statement | [`transfer`](development/extensions/CandidateI/Trace/TransferField.lean#L351) | none |
| **Theorem 6.3.** Strict cover criterion | [`symbols_values_of_strict_cover`](MahlerEquations/ArticleI/Main.lean#L629) = `theorem_6_3` | the whole statement | [`theorem_6_3`](development/extensions/CandidateI/Principal.lean#L559) | (a) |
|  | [`symbols_values_of_strict_cover_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L49) | the whole statement | the same theorem, with the argument | (a) |
| **Remark 6.4.** Covers from partitions | [`partition_of_denominator`](MahlerEquations/ArticleI/Results.lean#L360) | the cover given by a partition | [`partition_cover`](development/extensions/CandidateI/Printed/Partition.lean#L210) | none |
|  | [`partition_of_denominator_values`](MahlerEquations/ArticleI/Results.lean#L363) | the conclusion on values | [`partition_values`](development/extensions/CandidateI/Printed/Partition.lean#L264) | (a) |

## I.7. Separation for two coprime bases

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 7.1.** Separation by phases | [`score_bound`](MahlerEquations/ArticleI/Results.lean#L371) = `lemma_7_1` | the whole statement | [`score`](development/extensions/CandidateI/Printed/Score.lean#L203) | none |
| **Lemma 7.2.** Uncovered area for disjoint triangles | [`area_bound`](MahlerEquations/ArticleI/Results.lean#L374) = `lemma_7_2` | the whole statement | [`area_printed`](development/extensions/CandidateI/Printed/Area.lean#L264) | none |
| **Lemma 7.3.** Angles at a common scale | [`angle_stage`](MahlerEquations/ArticleI/Results.lean#L377) = `lemma_7_3` | the whole statement | [`anglestage`](development/extensions/CandidateI/Printed/Angles.lean#L199) | none |
| **Lemma 7.4.** Minors for the additional rays | [`ray_minors`](MahlerEquations/ArticleI/Results.lean#L380) = `lemma_7_4` | the whole statement | [`ray_minors`](development/extensions/CandidateI/Printed/RayMinors.lean#L130) | none |

## I.8. Bounds at a prescribed contracting place

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem 8.1.** Lower bounds at a prescribed place | [`lower_bound_of_strict_cover`](MahlerEquations/ArticleI/Main.lean#L657) = `theorem_8_1_cover` | the bound under the hypothesis of Theorem 6.3 | [`theorem_8_1_cover`](development/extensions/CandidateI/Principal.lean#L599) | (a) |
|  | [`lower_bound_of_two_prime_faces`](MahlerEquations/ArticleI/Main.lean#L684) = `theorem_8_1_face` | the bound under the hypothesis of Theorem 2.8 | [`theorem_8_1_face`](development/extensions/CandidateI/Principal.lean#L632) | none |
|  | [`finite_place_normalization`](MahlerEquations/ArticleI/Results.lean#L388) | on the formal statement (p. 47): the norm at a finite place is the absolute value of the article to a power at least 1, so a lower bound for the norm is a lower bound for the absolute value of the article | [`finite_place_normalization`](development/extensions/CandidateI/Direct.lean#L164) | none |
|  | [`lower_bound_of_strict_cover_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L55) | the bound under the hypothesis of Theorem 6.3 | the same theorem, with the argument | (a) |
| **Remark 8.2.** Dependence on the subspace theorem | no public name: see `coverage/I.tsv` | | | |
| **Corollary 8.3.** A common denominator in two directions | [`two_exponent_directions`](MahlerEquations/ArticleI/Results.lean#L385) = `corollary_8_3` | the whole statement | [`twodirections`](development/extensions/CandidateI/Forms.lean#L159) | none |
| **Lemma 8.4.** Width | [`width_mul`](MahlerEquations/ArticleI/Results.lean#L391) | the first assertion | [`width_mul`](development/extensions/CandidateI/Width.lean#L193) | none |
|  | [`exponent_span_of_dvd`](MahlerEquations/ArticleI/Results.lean#L394) | the second assertion | [`mem_diffSpan_of_dvd`](development/extensions/CandidateI/Width.lean#L282) | none |
| **Proposition 8.5.** Exponent differences | [`exponent_differences`](MahlerEquations/ArticleI/Results.lean#L400) = `proposition_8_5` | the inclusion and the last sentence | [`exponent_differences`](development/extensions/CandidateI/Direct/Parts.lean#L25) | none |
|  | [`exponent_span_of_solution`](MahlerEquations/ArticleI/Results.lean#L397) | the inclusion, and each reduced denominator divides the operator | [`diffspan`](development/extensions/CandidateI/Inclusion.lean#L53) | none |
| **Proposition 8.6.** Equivalent forms | [`span_eq_span_lcm`](MahlerEquations/ArticleI/Results.lean#L403) | (i), (ii): (i) if and only if (ii) | [`span_lcm`](development/extensions/CandidateI/Forms.lean#L81) | none |
|  | [`dim_iff_two_base_operator`](MahlerEquations/ArticleI/Results.lean#L406) | (i), (iii): (i) if and only if (iii) | [`iff_operator_printed`](development/extensions/CandidateI/Enlarge.lean#L318) | none |
|  | [`equations_of_common_denominator`](MahlerEquations/ArticleI/Results.lean#L409) | (i), (iv): (i) implies (iv) | [`equations_of_clearing`](development/extensions/CandidateI/Forms.lean#L117) | none |
|  | [`dim_of_equations`](MahlerEquations/ArticleI/Results.lean#L412) | (i), (iv): (iv) implies (i). It is also the last sentence of Proposition 8.5 | [`dim_of_equations`](development/extensions/CandidateI/Inclusion.lean#L75) | none |
| **Remark 8.7.** Four conditions | [`four_conditions`](MahlerEquations/ArticleI/Results.lean#L427) | (a), (b), (c), (d): the three implications | [`chain`](development/extensions/CandidateI/Printed/FourConditionsChain.lean#L63) | none |
|  | [`four_conditions_b_not_a`](MahlerEquations/ArticleI/Results.lean#L430) | the first example: (b) without (a) | [`first_example`](development/extensions/CandidateI/Printed/FourConditionsChain.lean#L152) | none |
|  | [`four_conditions_c_not_b`](MahlerEquations/ArticleI/Results.lean#L433) | the second example: (c) without (b) | [`second_example`](development/extensions/CandidateI/Printed/FourConditions.lean#L65) | none |
|  | [`four_conditions_d_not_c`](MahlerEquations/ArticleI/Results.lean#L436) | the third example: (d) without (c) | [`third_example`](development/extensions/CandidateI/Printed/FourConditions.lean#L92) | none |
| **Remark 8.8.** One equation in two bases | [`two_base_operator_example`](MahlerEquations/ArticleI/Results.lean#L415) | the product | [`twobases_product`](development/extensions/CandidateI/Examples.lean#L169) | none |
|  | [`not_two_dilations`](MahlerEquations/ArticleI/Results.lean#L418) | no operator in two dilations | [`not_two_dilations`](development/extensions/CandidateI/Examples.lean#L144) | none |
|  | [`indecomposable_exponents`](MahlerEquations/ArticleI/Results.lean#L421) | the three exponent vectors | [`indecomposable_iff`](development/extensions/CandidateI/Printed/ExampleMonoid.lean#L89) | none |
|  | [`twisted_products`](MahlerEquations/ArticleI/Results.lean#L424) | the last sentence, on twists | [`twist_product_example`](development/extensions/CandidateI/Printed/TwistExample.lean#L205) | none |

## I.9. Specialization under a finite coordinate trace

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 9.1.** Invariance of the limiting support | [`limiting_support_sup`](MahlerEquations/ArticleI/Results.lean#L441) | (b): the limiting support of a sum of two spaces is the union | [`lam_sup`](development/extensions/CandidateI/Thin/Invariance.lean#L263) | none |
|  | [`limiting_support_of_classes`](MahlerEquations/ArticleI/Results.lean#L444) | (a): the limiting support depends only on the space of classes | [`limitingSupport_eq_of_printed`](development/extensions/CandidateI/Thin/ConsInv.lean#L179) | none |
|  | [`limiting_support_empty_iff`](MahlerEquations/ArticleI/Results.lean#L447) | (a): the limiting support is empty exactly when the space of classes is zero | [`limitingSupport_eq_empty_iff_printed`](development/extensions/CandidateI/Thin/ConsInv.lean#L194) | none |
|  | [`limiting_support_closed`](MahlerEquations/ArticleI/Results.lean#L450) | (a): the limiting support is closed | [`limSupport_closed`](development/extensions/CandidateI/Thin/Families.lean#L155) | none |
|  | [`limiting_support_mul`](MahlerEquations/ArticleI/Results.lean#L453) | (b): multiplication by a polynomial does not enlarge the limiting support | [`limitingSupport_mul_sub`](development/extensions/CandidateI/Thin/ConsInv.lean#L104) | none |
|  | [`limiting_support_monomial`](MahlerEquations/ArticleI/Results.lean#L456) | (b): multiplication by a monomial does not change it | [`limitingSupport_monomial`](development/extensions/CandidateI/Thin/ConsInv.lean#L112) | none |
|  | [`limiting_support_extend`](MahlerEquations/ArticleI/Results.lean#L459) | (c): a larger set of primes | [`limSupport_extend`](development/extensions/CandidateI/Thin/InvarianceS.lean#L81) | none |
| **Theorem 9.2.** Finite trace of the limiting support | [`rank_preservation_of_finite_trace`](MahlerEquations/ArticleI/Main.lean#L755) = `theorem_9_2_introduction` | as stated in the introduction: rank and ideal | [`theorem_9_2_introduction`](development/extensions/CandidateI/Principal.lean#L710) | none |
|  | [`finite_trace_values_and_bound`](MahlerEquations/ArticleI/Main.lean#L782) = `theorem_9_2_ac` | (a), (c) | [`theorem_9_2_ac`](development/extensions/CandidateI/Principal.lean#L746) | none |
|  | [`finite_trace_linear_bound`](MahlerEquations/ArticleI/Main.lean#L808) = `theorem_9_2_b` | (b): whole, with Lemma 3.3 as a hypothesis | [`theorem_9_2_b`](development/extensions/CandidateI/Principal.lean#L774) | none; Lemma 3.3, which needs (a), is a hypothesis |
|  | [`finite_trace_three_assertions`](MahlerEquations/ArticleI/Main.lean#L836) = `theorem_9_2` | (a), (b), (c) | [`theorem_9_2`](development/extensions/CandidateI/Direct.lean#L318) | (a) |
|  | [`finite_trace_ac`](MahlerEquations/ArticleI/Results.lean#L465) | (a), (c) | [`thin_ac_proved`](development/extensions/CandidateI/Thin/FinalMain.lean#L55) | none |
|  | [`finite_trace_theorem`](MahlerEquations/ArticleI/Results.lean#L468) | (a), (b), (c): the three assertions, as one defined proposition. Written out, it is `finite_trace_three_assertions` in `Main.lean` | [`theorem_9_2`](development/extensions/CandidateI/Thin/FromInput.lean#L33) | (a) |
|  | [`finite_trace_linear_bound_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L96) | (b) | the same theorem, with the argument | (a) |
|  | [`finite_trace_three_assertions_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L138) | with the published input as a hypothesis | the same theorem, with the argument | (a) |
| **Proposition 9.3.** Recognizing a finite trace | [`trace_recognition`](MahlerEquations/ArticleI/Results.lean#L519) = `proposition_9_3` | (a), (b), (b)(i), (b)(ii), (b)(iii), (c) | [`recognize`](development/extensions/CandidateI/Trace/Recognize.lean#L475) | none |
|  | [`trace_finite_of_rays`](MahlerEquations/ArticleI/Results.lean#L471) | (b)(i), (b)(iii): (iii) implies (i) | [`trace_finite`](development/extensions/CandidateI/Thin/TraceTest.lean#L291) | none |
|  | [`trace_finite_of_restriction`](MahlerEquations/ArticleI/Results.lean#L474) | the sufficient condition stated after the proposition | [`trace_finite_of_restriction`](development/extensions/CandidateI/Thin/TraceTest.lean#L497) | none |
|  | [`trace_bound_attained`](MahlerEquations/ArticleI/Results.lean#L549) | (a): the bound is attained | [`attained`](development/extensions/CandidateI/Trace/Attained.lean#L345) | none |
| **Remark 9.4.** Scope of the finite-trace condition | no public name: see `coverage/I.tsv` | | | |
| **Corollary 9.5.** Several bases | [`several_bases_linear_bound`](MahlerEquations/ArticleI/Results.lean#L480) = `corollary_9_5` | the three assertions for the same list. `PartA`: the values have transcendence degree the rank of the classes, and the affine forms of the list generate their relations. `PartB` and `PartC`: the lower bounds of Theorem 9.2 (b) and (c) | [`corollary_9_5`](development/extensions/CandidateI/Thin/FromInput.lean#L46) | (a) |
|  | [`several_bases`](MahlerEquations/ArticleI/Results.lean#L477) | assertions (a) and (c), without an input | [`steps_printed_euler`](development/extensions/CandidateI/Thin/ConsEuler.lean#L121) | none |
|  | [`example_six_ten_fifteen`](MahlerEquations/ArticleI/Results.lean#L483) | the example after the corollary | [`example_6_10_15_N`](development/extensions/CandidateI/Thin/ConsExample.lean#L51) | none |
| **Lemma 9.6.** Families of regions | [`families_of_regions_printed`](MahlerEquations/ArticleI/Results.lean#L522) = `lemma_9_6` | (i), (ii), (iii) | [`families`](development/extensions/CandidateI/Trace/PrintedFamilies.lean#L150) | none |
|  | [`families_of_regions`](MahlerEquations/ArticleI/Results.lean#L486) | the choices exist | [`famChoice_exists`](development/extensions/CandidateI/Thin/Families.lean#L355) | none |
| **Lemma 9.7.** No short relations | [`short_relations`](MahlerEquations/ArticleI/Results.lean#L567) = `lemma_9_7` | the whole statement | the same theorem, with the argument | (a) |
|  | [`short_relations_at_one_scale`](MahlerEquations/ArticleI/Results.lean#L570) | at one scale, with a threshold explicit in terms of the one of Lemma 3.3 (compare Remark 9.15 (3)) | [`nr_at`](development/extensions/CandidateI/Thin/NoRelations.lean#L228) | none |
|  | [`short_relations_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L113) | with the published input as a hypothesis | the same theorem, with the argument | (a) |
| **Lemma 9.8.** Simultaneous phases | [`simultaneous_phases_of_families`](MahlerEquations/ArticleI/Results.lean#L492) = `lemma_9_8` | the printed lemma, with the exceptional sets and the clause on clean indices | [`phases_fam`](development/extensions/CandidateI/Thin/PhasesFam.lean#L51) | none |
|  | [`simultaneous_phases`](MahlerEquations/ArticleI/Results.lean#L489) | simultaneous phases for arbitrary divisors. The printed lemma is `simultaneous_phases_of_families` | [`phases`](development/extensions/CandidateI/Thin/PhasesFam.lean#L26) | none |
| **Lemma 9.9.** Packets | [`packet_lemma`](MahlerEquations/ArticleI/Results.lean#L525) = `lemma_9_9` | (i), (ii), (iii) | [`packet_lemma`](development/extensions/CandidateI/Trace/PacketLemma.lean#L167) | none |
| **Lemma 9.10.** Compressed multiplication | [`compression_list`](MahlerEquations/ArticleI/Results.lean#L546) = `lemma_9_10` | (i), (ii), (iii) | [`compression_list`](development/extensions/CandidateI/Trace/RankList.lean#L379) | none |
| **Lemma 9.11.** A linear Plünnecke inequality | [`linear_pluennecke`](MahlerEquations/ArticleI/Results.lean#L495) | the displayed inequality | [`iterate_le`](development/extensions/CandidateI/Petridis.lean#L184) | none |
|  | [`linear_pluennecke_lower`](MahlerEquations/ArticleI/Results.lean#L498) | the consequence | [`lower_bound`](development/extensions/CandidateI/Petridis.lean#L205) | none |
| **Proposition 9.12.** Rank after compression | [`rank_of_list_for_choice`](MahlerEquations/ArticleI/Results.lean#L537) = `proposition_9_12` | the two rank inequalities, for the numbers `q` and `c` of every choice of the rotations, with the packets of Lemma 9.9 | [`rank_list_choice`](development/extensions/CandidateI/Direct/Section9.lean#L98) | none |
|  | [`rank_of_list`](MahlerEquations/ArticleI/Results.lean#L531) | the two rank inequalities for an adapted list, for some `q` and `c`. For the numbers of the article, see `rank_of_list_for_choice` | [`rank_list`](development/extensions/CandidateI/Trace/RankList.lean#L447) | none |
|  | [`rank_after_compression`](MahlerEquations/ArticleI/Results.lean#L534) | the lower bound for the rank, with the constants of the choices made in the article, from the conclusion of Lemma 9.8 | [`compression_of_phases`](development/extensions/CandidateI/Trace/RankList.lean#L401) | none |
| **Lemma 9.13.** Specialization from packets | [`specialization_from_packets`](MahlerEquations/ArticleI/Results.lean#L561) = `lemma_9_13` | the whole statement | [`lemma_9_13_field`](development/extensions/CandidateI/Sections/PacketTransferField.lean#L179) | none |
| **Lemma 9.14.** Nested scales | [`nested_scales_timing`](MahlerEquations/ArticleI/Results.lean#L510) = `lemma_9_14_i` | (i), with an explicit threshold | [`timing_explicit`](development/extensions/CandidateI/Direct/Section9.lean#L70) | none |
|  | [`nested_scales_persist_from_one`](MahlerEquations/ArticleI/Results.lean#L513) = `lemma_9_14_ii` | (ii), for divisors nested from time 1 | [`persist_one`](development/extensions/CandidateI/Direct/Section9.lean#L52) | none |
|  | [`nested_scales_one`](MahlerEquations/ArticleI/Results.lean#L501) | (i): for m = 1 | [`one`](development/extensions/CandidateI/Nested.lean#L56) | none |
|  | [`nested_scales`](MahlerEquations/ArticleI/Results.lean#L504) | (i): for m ≥ 2 | [`timing`](development/extensions/CandidateI/Scales.lean#L754) | none |
|  | [`nested_scales_persist`](MahlerEquations/ArticleI/Results.lean#L507) | (ii) | [`persist`](development/extensions/CandidateI/Nested.lean#L37) | none |
|  | [`nested_scales_effective`](MahlerEquations/ArticleI/Results.lean#L516) | (i) for rational data, with a threshold given by a computable formula (Remark 9.15 (3)) | [`timing_effective`](development/extensions/CandidateI/Direct/Effective.lean#L82) | none |
| **Remark 9.15.** Where the subspace theorem enters | [`trace_theorem_from_short_relations`](MahlerEquations/ArticleI/Results.lean#L564) | Theorem 9.2 from the statement of Lemma 9.7 | [`theorem_9_2_of_noRelations`](development/extensions/CandidateI/Sections/ShortRelations.lean#L175) | none; Lemma 9.7, which needs (a), is a hypothesis |

## I.10. Descent in the degree of a relation

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem 10.1.** Degree descent under the band condition | [`band_independence_at_place`](MahlerEquations/ArticleI/Main.lean#L871) = `theorem_10_1_independence` | the first assertion, independence | [`theorem_10_1`](development/extensions/CandidateI/Direct.lean#L356) | (a) |
|  | [`band_measure`](MahlerEquations/ArticleI/Results.lean#L587) = `theorem_10_1_measure` | the measure | [`band_measure`](development/extensions/CandidateI/AnyBasis/Descent.lean#L373) | (a) |
|  | [`band_independence`](MahlerEquations/ArticleI/Results.lean#L581) | independence over a number field that contains the point, at some contracting place, for every choice of the integral bases | [`band_independence`](development/extensions/CandidateI/AnyBasis/Descent.lean#L302) | (a) |
|  | [`band_independence_algebraic`](MahlerEquations/ArticleI/Results.lean#L584) | independence over the field of all algebraic numbers, for the values in the completion. In the form of the article, it is `band_independence_at_place` in `Main.lean` | [`band_independence_algebraic`](development/extensions/CandidateI/AnyBasis/Descent.lean#L319) | (a) |
|  | [`band_measure_displayed`](MahlerEquations/ArticleI/Results.lean#L590) | the constant displayed after the theorem | [`band_measure_displayed`](development/extensions/CandidateI/AnyBasis/Descent.lean#L353) | (a) |
|  | [`band_series_summable`](MahlerEquations/ArticleI/Results.lean#L593) | the series converge at the contracting places | [`summable_series`](development/extensions/CandidateI/AnyBasis/Descent.lean#L291) | none |
|  | [`band_series_summable_complex`](MahlerEquations/ArticleI/Results.lean#L596) | the series converge in a complex embedding | [`summable_series_complex`](development/extensions/CandidateI/AnyBasis/Descent.lean#L404) | none |
|  | [`band_independence_at_place_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L143) | with the published input as a hypothesis | the same theorem, with the argument | (a) |
| **Lemma 10.2.** Rational operators | [`rational_operators_band`](MahlerEquations/ArticleI/Results.lean#L575) = `lemma_10_2` | the whole statement | [`typedRank`](development/article-one/ArticleOne/I4DescensoRationalBands.lean#L330) | none |
| **Lemma 10.3.** Prefix estimate | [`prefix_estimate`](MahlerEquations/ArticleI/Results.lean#L578) = `lemma_10_3` | the whole statement | [`prefixEstimateAtContracting`](development/article-one/ArticleOne/I4DescensoPrefix.lean#L20) | none |

## I.11. Isolating a Taylor coefficient

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 11.1.** Tied valuations | [`tied_valuations`](MahlerEquations/ArticleI/Results.lean#L601) | the first part | [`tied_valuations`](development/extensions/CandidateI/Printed/Carry.lean#L31) | none |
|  | [`active_boxes`](MahlerEquations/ArticleI/Results.lean#L604) | the second part | [`carry_active`](development/extensions/CandidateI/Printed/Carry.lean#L76) | none |
|  | [`no_multiple`](MahlerEquations/ArticleI/Results.lean#L607) | the last sentence | [`carry_no_multiple`](development/extensions/CandidateI/Printed/Carry.lean#L217) | none |
| **Lemma 11.2.** Coefficient window | [`coefficient_window`](MahlerEquations/ArticleI/Results.lean#L610) = `lemma_11_2` | the whole statement | [`signed_lemma`](development/extensions/CandidateI/Printed/Descent.lean#L72) | (a) |

## I.12. Detecting the leading term

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 12.1.** Nonvanishing of the leading term | [`leading_term_detected`](MahlerEquations/ArticleI/Results.lean#L615) = `lemma_12_1` | the whole statement | [`detect_row`](development/extensions/CandidateI/Printed/Descent.lean#L183) | (a) |

## I.13. Iteration and the rank theorem

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 13.1.** Lowering the degree of a relation | [`one_descent_step`](MahlerEquations/ArticleI/Results.lean#L626) = `lemma_13_1` | the whole statement | [`every_step`](development/extensions/CandidateI/Printed/Descent.lean#L278) | (a) |
| **Lemma 13.2.** Rotation of classes | [`rotation_of_classes`](MahlerEquations/ArticleI/Results.lean#L620) = `lemma_13_2` | rotation of classes. The automorphism is the definition `I4Descenso.PrintedRotation.rotclasses`, a `K`-linear equivalence of the space of classes with itself; this theorem says that it sends `[f]` to `[f(ζz)]` | [`rotclasses_apply`](development/article-one/ArticleOne/I4DescensoPrintedRotClasses.lean#L43) | none |
| **Corollary 13.3.** Bound at a point satisfying (PS) | [`lower_bound_of_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L629) = `corollary_13_3` | the whole statement | [`markedbound`](development/extensions/CandidateI/Orbits/MarkedBound.lean#L239) | (a) |
| **Theorem 13.4.** Descent for a single series | [`single_series`](MahlerEquations/ArticleI/Results.lean#L632) | the first assertion | [`single_series`](development/extensions/CandidateI/AnyBasis/Descent.lean#L392) | (a) |
|  | [`single_series_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L635) | under (PS) with e = 1 | [`single_series_pisot_salem`](development/extensions/CandidateI/AnyBasis/Descent.lean#L415) | (a) |
|  | [`lambert_sum_transcendental`](MahlerEquations/ArticleI/Results.lean#L638) | the last display | [`intBase`](development/article-one/ArticleOne/I4DescensoLambertBase.lean#L165) | (a) |

## I.14. Sparse specialization at a prescribed algebraic point

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem 14.1.** Values for polynomial right-hand sides | [`polynomial_seed_values`](MahlerEquations/ArticleI/Main.lean#L891) = `theorem_14_1` | rank and ideal | [`theorem_14_1`](development/extensions/CandidateI/Principal.lean#L808) | (b) |
|  | [`polynomial_seed_lower_bound`](MahlerEquations/ArticleI/Main.lean#L913) = `theorem_14_1_measure` | the lower bound | [`theorem_14_1_measure`](development/extensions/CandidateI/Principal.lean#L830) | (b) |
|  | [`polynomial_seed_measure`](MahlerEquations/ArticleI/Results.lean#L643) | the lower bound | [`measure`](development/article-one/ArticleOne/Endpoints.lean#L27) | (b) |
|  | [`polynomial_seed_values_of_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L61) | rank and ideal | the same theorem, with the argument | (b) |
|  | [`polynomial_seed_lower_bound_of_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L67) | the lower bound | the same theorem, with the argument | (b) |
| **Lemma 14.2.** Moduli with small group exponent | [`small_exponent_moduli`](MahlerEquations/ArticleI/Results.lean#L646) | the modulus | [`spMod`](development/article-one/ArticleOne/I4BaseSaving.lean#L90) | none |
|  | [`small_exponent_residues`](MahlerEquations/ArticleI/Results.lean#L649) | the number of residues | [`residues`](development/article-one/ArticleOne/I4BaseMod.lean#L36) | none |
| **Lemma 14.3.** Contact for sections of a sparse series | [`sparse_contact_printed`](MahlerEquations/ArticleI/Results.lean#L652) = `lemma_14_3` | the whole statement | [`lemma_14_3`](development/extensions/CandidateI/Sections/ContactPrintedInputs.lean#L21) | (b) |
|  | [`sparse_contact_from_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L118) | with the published input as a hypothesis | the same theorem, with the argument | (b) |
| **Corollary 14.4.** Polynomial right-hand sides at contracting places | [`polynomial_seed_values_at_place`](MahlerEquations/ArticleI/Main.lean#L949) = `corollary_14_4` | rank and ideal | [`corollary_14_4`](development/extensions/CandidateI/Principal.lean#L869) | (b) |
|  | [`polynomial_seed_lower_bound_at_place`](MahlerEquations/ArticleI/Main.lean#L971) = `corollary_14_4_measure` | the lower bound | [`corollary_14_4_measure`](development/extensions/CandidateI/Principal.lean#L891) | (b) |
|  | [`polynomial_seed_values_at_place_of_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L78) | rank and ideal | the same theorem, with the argument | (b) |
|  | [`polynomial_seed_lower_bound_at_place_of_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L84) | the lower bound | the same theorem, with the argument | (b) |

## I.15. Uniform contact and the proof of Theorem B

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Corollary 15.1.** Pairwise coprime bases | [`pairwise_coprime_bases`](MahlerEquations/ArticleI/Results.lean#L657) = `corollary_15_1` | the whole statement | [`corollary_13_1`](development/article-one/ArticleOne/BArticle.lean#L44) | none |
| **Lemma 15.2.** Periodicity test | [`periodicity_test`](MahlerEquations/ArticleI/Results.lean#L660) = `lemma_15_2` | the whole statement | [`test13A`](development/article-one/ArticleOne/BPeriod.lean#L152) | none |
| **Lemma 15.3.** Uniform contact for valuation weights | [`uniform_contact`](MahlerEquations/ArticleI/Results.lean#L663) = `lemma_15_3` | the whole statement | [`contact13B`](development/article-one/ArticleOne/BContact.lean#L75) | none |
| **Corollary 15.4.** Valuation weights at a finite place | [`valuation_weights_at_place`](MahlerEquations/ArticleI/Main.lean#L1002) = `corollary_15_4` | rank and ideal | [`corollary_15_4`](development/extensions/CandidateI/Principal.lean#L923) | none |
|  | [`valuation_weights_finite_place`](MahlerEquations/ArticleI/Results.lean#L666) | the whole statement | [`corollary_15_4`](development/extensions/CandidateI/ValuePlaceMain.lean#L331) | none |

## I.16. Iterates and valuation weights

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Proposition 16.1.** Convex regions and omitted columns | [`convex_regions`](MahlerEquations/ArticleI/Results.lean#L674) | values, when the support spans at most two dimensions or the trace is finite | [`grid_convex`](development/extensions/CandidateI/GridConvex.lean#L195) | none |
|  | [`convex_regions_functions`](MahlerEquations/ArticleI/Results.lean#L683) | the functions | [`grid_convex_functions`](development/extensions/CandidateI/GridFunctions.lean#L150) | none |
|  | [`convex_regions_polynomial`](MahlerEquations/ArticleI/Results.lean#L677) | values, when only the iota-entry occurs | [`grid_convex_iota`](development/extensions/CandidateI/GridConvex.lean#L230) | (b) |
|  | [`convex_regions_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L680) | values at a point with (PS) | [`grid_convex_marked`](development/extensions/CandidateI/GridConvex.lean#L259) | (a) |
| **Corollary 16.2.** The first N powers | [`first_powers_polynomial_seed`](MahlerEquations/ArticleI/Results.lean#L686) | the values, when only the ι-entry is nonzero | [`firstpowers_iota`](development/extensions/CandidateI/PlaceCompositions.lean#L117) | (b) |
|  | [`first_powers_finite_trace`](MahlerEquations/ArticleI/Results.lean#L689) | the values, under Theorem 9.2 | [`firstpowers_thin_case`](development/extensions/CandidateI/Thin/ConsMain.lean#L26) | none |
|  | [`first_powers_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L737) | the values, under (PS) | [`first_powers_marked`](development/extensions/CandidateI/Printed/FirstPowersPrinted.lean#L120) | (a) |
|  | [`first_powers_two_directions`](MahlerEquations/ArticleI/Results.lean#L740) | the values, with two exponent directions | [`first_powers_two`](development/extensions/CandidateI/Printed/FirstPowersPrinted.lean#L131) | none |
|  | [`first_powers_polynomial`](MahlerEquations/ArticleI/Results.lean#L743) | the values, when only the ι-entry is nonzero | [`first_powers_only_iota`](development/extensions/CandidateI/Printed/FirstPowersPrinted.lean#L162) | (b) |
|  | [`first_powers_trace`](MahlerEquations/ArticleI/Results.lean#L746) | the values, with a finite trace | [`first_powers_finite_trace`](development/extensions/CandidateI/Printed/FirstPowersPrinted.lean#L169) | none |
|  | [`first_powers_functions`](MahlerEquations/ArticleI/Results.lean#L749) | the functions | [`first_powers_of_z`](development/extensions/CandidateI/Printed/FirstPowersPrinted.lean#L182) | none |
|  | [`first_powers_derivatives_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L752) | the derivatives, under (PS) | [`jets_marked`](development/extensions/CandidateI/Printed/JetsPrinted.lean#L105) | (a) |
|  | [`first_powers_derivatives_two_directions`](MahlerEquations/ArticleI/Results.lean#L755) | the derivatives, with two exponent directions | [`jets_two`](development/extensions/CandidateI/Printed/JetsPrinted.lean#L116) | none |
|  | [`first_powers_derivatives_trace`](MahlerEquations/ArticleI/Results.lean#L758) | the derivatives, with a finite trace | [`jets_finite_trace`](development/extensions/CandidateI/Printed/JetsPrinted.lean#L126) | none |
|  | [`first_powers_derivatives_functions`](MahlerEquations/ArticleI/Results.lean#L761) | the derivatives of the functions | [`jets_of_z`](development/extensions/CandidateI/Printed/JetsPrinted.lean#L137) | none |
| **Lemma 16.3.** Coprime groups of denominators | [`private_factors`](MahlerEquations/ArticleI/Results.lean#L764) | the first part | [`privfactors`](development/extensions/CandidateI/Printed/Classes.lean#L116) | none |
|  | [`pairwise_coprime_classes`](MahlerEquations/ArticleI/Results.lean#L767) | the second part | [`coprime_independent`](development/extensions/CandidateI/Printed/Classes.lean#L179) | none |
| **Corollary 16.4.** Boundary of a rectangle of iterates | [`rectangle_functions`](MahlerEquations/ArticleI/Results.lean#L692) | the functions and their derivatives | [`rectangle_functions`](development/extensions/CandidateI/Printed/RectangleFunctions.lean#L305) | none |
|  | [`rectangle_values`](MahlerEquations/ArticleI/Results.lean#L695) | values, for at most two primes | [`rectangle_small`](development/extensions/CandidateI/PlaceCompositions.lean#L711) | none |
|  | [`rectangle_values_polynomial`](MahlerEquations/ArticleI/Results.lean#L698) | values, when only the iota-entry occurs | [`rectangle_iota`](development/extensions/CandidateI/PlaceCompositions.lean#L677) | (b) |
|  | [`rectangle_derivatives_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L701) | values of the Euler derivatives at a point with (PS), for at most two primes, or for a polynomial right-hand side | [`jetsAt`](development/article-one/ArticleOne/I4BaseSeedBoxValues.lean#L83) | (a) |
|  | [`rectangle_ordinary_derivatives_pisot_salem`](MahlerEquations/ArticleI/Results.lean#L704) | values of the ordinary derivatives at a point with (PS), for at most two primes, or for a polynomial right-hand side | [`ordinaryAt`](development/article-one/ArticleOne/I4BaseSeedBoxJets.lean#L99) | (a) |
| **Proposition 16.5.** Orbit criterion | [`orbit_criterion`](MahlerEquations/ArticleI/Results.lean#L782) = `proposition_16_5` | the whole statement | [`orbitcriterion`](development/extensions/CandidateI/Orbits/Criterion.lean#L212) | none |
|  | [`orbit_relation`](MahlerEquations/ArticleI/Results.lean#L707) | when a relation exists | [`orbit_iff_monoid`](development/extensions/CandidateI/Orbits.lean#L285) | none |
|  | [`orbit_converse`](MahlerEquations/ArticleI/Results.lean#L710) | the converse | [`orbit_converse_monoid`](development/extensions/CandidateI/BridgeOrbit.lean#L57) | none |
| **Remark 16.6.** One base | [`one_base`](MahlerEquations/ArticleI/Results.lean#L731) | the criterion for an equation in one base | [`mahlerEquation_iff`](development/extensions/CandidateI/Values/OneBase.lean#L234) | none |
|  | [`one_base_pascal`](MahlerEquations/ArticleI/Results.lean#L734) | the last assertion, on G | [`pascal_no_equation`](development/extensions/CandidateI/Values/OneBase.lean#L379) | none |
| **Lemma 16.7.** Rotated differences | [`rotated_differences_several`](MahlerEquations/ArticleI/Results.lean#L785) = `lemma_16_7_2` | (2) | [`rotdiff_two`](development/extensions/CandidateI/Orbits/RotDiffSeveral.lean#L581) | none |
|  | [`rotated_differences_in_class`](MahlerEquations/ArticleI/Results.lean#L716) = `lemma_16_7_1` | (1), both clauses | [`rotated_difference`](development/extensions/CandidateI/Direct/Parts.lean#L43) | none |
|  | [`rotated_differences`](MahlerEquations/ArticleI/Results.lean#L713) | (1): (1), second clause: an equation without the variable of `p` | [`rotdiff`](development/extensions/CandidateI/RotDiff.lean#L485) | none |
|  | [`rotated_differences_solution`](MahlerEquations/ArticleI/Results.lean#L719) | (1), first clause: the difference lies in the class 𝓕 | [`rotdiff_solution`](development/extensions/CandidateI/RotDiff.lean#L495) | none |
| **Corollary 16.8.** Points moved by a local automorphism | [`moved_points_one`](MahlerEquations/ArticleI/Results.lean#L722) = `corollary_16_8_1` | (1) | [`movedpoints_one_printed`](development/extensions/CandidateI/MovedPointsRoots.lean#L64) | none |
|  | [`moved_points_complex`](MahlerEquations/ArticleI/Results.lean#L725) = `corollary_16_8_3` | (3) | [`movedpoints_three`](development/extensions/CandidateI/MovedPointsComplex.lean#L31) | none |
|  | [`moved_points_opposite`](MahlerEquations/ArticleI/Results.lean#L728) = `corollary_16_8_4` | (4) | [`movedpoints_four`](development/extensions/CandidateI/MovedPoints.lean#L96) | none |
|  | [`moved_points_two_adic`](MahlerEquations/ArticleI/Results.lean#L788) = `corollary_16_8_2` | (2) | [`movedpoints_two`](development/extensions/CandidateI/Orbits/MovedTwoAdic.lean#L229) | none |
|  | [`moved_points_convergence`](MahlerEquations/ArticleI/Results.lean#L791) | the values are absolutely convergent sums | [`combination_absolute`](development/extensions/CandidateI/Orbits/MovedValues.lean#L50) | none |
| **Corollary 16.9.** Joint transcendence at moved points | [`moved_points_joint`](MahlerEquations/ArticleI/Results.lean#L794) | the first assertion | [`movedjoint`](development/extensions/CandidateI/Orbits/MovedJoint.lean#L239) | none |
|  | [`moved_points_joint_two_adic`](MahlerEquations/ArticleI/Results.lean#L797) | the second assertion | [`movedjoint_two`](development/extensions/CandidateI/Orbits/MovedTwoAdic.lean#L285) | none |
|  | [`moved_points_joint_two_adic_independent`](MahlerEquations/ArticleI/Results.lean#L800) | the last clause, independence | [`movedjoint_two_independent`](development/extensions/CandidateI/Orbits/MovedTwoAdic.lean#L302) | none |
| **Corollary 16.10.** Rotations and dilations | [`periodic_weights`](MahlerEquations/ArticleI/Results.lean#L770) = `corollary_16_10` | the formula for the rank of values at rotated and dilated arguments | [`corollary_16_10`](development/extensions/CandidateI/Weights/Rotations.lean#L34) | none |
|  | [`periodic_weights_at_place`](MahlerEquations/ArticleI/Results.lean#L773) | the sentence after the proof, at every contracting place | [`corollary_16_10_place`](development/extensions/CandidateI/Weights/Rotations.lean#L62) | none |
| **Corollary 16.11.** Parameter derivatives | [`parameter_derivatives`](MahlerEquations/ArticleI/Results.lean#L776) = `corollary_16_11` | the whole statement | [`corollary_16_11`](development/extensions/CandidateI/Weights/ParameterDerivatives.lean#L236) | (b) |
| **Corollary 16.12.** Two seeds together | [`joint_seeds`](MahlerEquations/ArticleI/Results.lean#L779) = `corollary_16_12` | the whole statement | [`corollary_16_12`](development/extensions/CandidateI/Weights/JointSeeds.lean#L248) | none |

## I.17. Limits of the methods and Conjecture C

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Proposition 17.1.** Rank preservation and lifting | [`rank_iff_lifting`](MahlerEquations/ArticleI/Results.lean#L805) = `proposition_17_1` | (1. 2.) | [`proposition_17_1`](development/extensions/CandidateI/EquivCL.lean#L340) | none |
| **Proposition 17.2.** Small weights and a new relation at a point | [`small_weights_outside`](MahlerEquations/ArticleI/Results.lean#L835) = `proposition_17_2` | the whole statement | [`bandfailure_outside`](development/extensions/CandidateI/Printed/SparseOutside.lean#L233) | none |
|  | [`small_weights`](MahlerEquations/ArticleI/Results.lean#L817) | all sentences except the last | [`bandfailure`](development/extensions/CandidateI/Orbits/SmallWeights.lean#L204) | none |
| **Corollary 17.3.** A single orbit | [`common_place_of_contracting_place`](MahlerEquations/ArticleI/Main.lean#L1024) = `corollary_17_3` | the first assertion | [`corollary_17_3`](development/extensions/CandidateI/Principal.lean#L945) | (a) |
|  | [`common_place_any_field`](MahlerEquations/ArticleI/Results.lean#L808) | the first assertion | [`onePlace_printed`](development/extensions/CandidateI/OnePlaceFinite.lean#L333) | (a) |
|  | [`transfer_along_orbit`](MahlerEquations/ArticleI/Results.lean#L838) | the second assertion | [`singleorbit_transfer`](development/extensions/CandidateI/Orbits/SingleOrbit.lean#L107) | (a) |
|  | [`common_place_of_contracting_place_of_evertse`](MahlerEquations/ArticleI/PublishedInputs.lean#L90) | the first assertion | the same theorem, with the argument | (a) |

## Article I: statements of the text without a number

| Place | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| Abstract, first paragraph | [`opening_series_relations`](MahlerEquations/ArticleI/Main.lean#L227) = `abstract_statement` | the two sentences on G: any two of the three values are independent, and the equation gives every relation | [`abstract_statement`](development/extensions/CandidateI/Principal.lean#L209) | none |
| Section 1.3 | [`smooth_exponent_series_transcendental`](MahlerEquations/ArticleI/Main.lean#L245) = `introduction_value` | the value f(2/3) | [`introduction_value`](development/extensions/CandidateI/Principal.lean#L228) | none |
| Section 1, "Functional rank" | [`functional_rank_eq_class_rank`](MahlerEquations/ArticleI/Main.lean#L255) = `functional_rank` | the displayed rank formula | [`functional_rank`](development/extensions/CandidateI/Principal.lean#L239) | none |
| One common prime | [`lower_bound_of_common_prime`](MahlerEquations/ArticleI/Main.lean#L714) = `common_prime` | the displayed bound | [`common_prime`](development/extensions/CandidateI/Principal.lean#L666) | none |
| The series displayed after Theorem 14.1 | [`three_prime_series_transcendental`](MahlerEquations/ArticleI/Main.lean#L934) = `series_after_14_1` | the series displayed after Theorem 14.1 | [`series_after_14_1`](development/extensions/CandidateI/Principal.lean#L854) | (b) |
| Abstract | [`infinite_lambert_subsums`](MahlerEquations/ArticleI/Main.lean#L481) | fourth paragraph: 2^ℵ0 independent sums, and the case 1/2 | [`abstract_infinite_subsums`](development/extensions/CandidateI/InfinitePrimes.lean#L101) | none |
| p. 2 | [`rational_series_iff`](MahlerEquations/ArticleI/Results.lean#L164) | a power series is rational in the sense of the formal statements exactly when it is the expansion of an element of K(z) | [`mem_rational_iff`](development/extensions/CandidateI/Direct.lean#L39) | none |
| p. 2 | [`class_rank_eq_laurent`](MahlerEquations/ArticleI/Results.lean#L167) | a list has the same rank in K[[z]] modulo rational functions as in K((z))/K(z) | [`class_rank_eq_laurent`](development/extensions/CandidateI/Direct.lean#L89) | none |
| p. 4 | [`opening_values`](MahlerEquations/ArticleI/Results.lean#L170) | any two of G(a), G(a^2), G(a^3) are independent and every relation follows from the equation, at every contracting place | [`values_at_place`](development/extensions/CandidateI/Opening/PascalPlaces.lean#L143) | none |
| p. 4 | [`opening_values_two_adic`](MahlerEquations/ArticleI/Results.lean#L173) | the 2-adic case, at 2/3 and at 2 | [`opening_two_adic`](development/extensions/CandidateI/Opening/PascalPlaces.lean#L205) | none |
| p. 4 | [`opening_grid`](MahlerEquations/ArticleI/Results.lean#L182) | the grid of iterates: a transcendence basis, and the degree with the first two derivatives | [`opening_grid`](development/extensions/CandidateI/Opening/Grid.lean#L137) | none |
| p. 6 | [`ordered_factorizations`](MahlerEquations/ArticleI/Results.lean#L176) | ordered factorizations for distinct sets of primes | [`ordered_independent`](development/extensions/CandidateI/Opening/Ordered.lean#L198) | (b) |
| p. 6 | [`divisor_series`](MahlerEquations/ArticleI/Results.lean#L179) | the divisor series | [`opening_divisors`](development/extensions/CandidateI/Opening/Divisors.lean#L110) | none |
| p. 6 | [`ordered_factorizations_support`](MahlerEquations/ArticleI/Results.lean#L185) | the limiting support is the whole simplex | [`ordered_limiting`](development/extensions/CandidateI/Opening/Grid.lean#L409) | none |
| p. 8 | [`coefficient_of_prime_divisors`](MahlerEquations/ArticleI/Results.lean#L188) | for an arbitrary set S of primes, the coefficient of z^n in G_S or T_S depends only on which prime divisors of n belong to S | [`coefficient_of_prime_divisors`](development/extensions/CandidateI/InfinitePrimes.lean#L59) | none |
| 9.7 | [`packets_of_families`](MahlerEquations/ArticleI/Results.lean#L528) | Lemmas 9.7, 9.8 and 9.9 together: the packets for the families of Lemma 9.6, where (NR) is not a hypothesis | [`packets_of_input`](development/extensions/CandidateI/Thin/FromInput.lean#L101) | (a) |
| Section 14 | [`three_prime_series_transcendental_of_logarithms`](MahlerEquations/ArticleI/PublishedInputs.lean#L73) | the series displayed after Theorem 14.1 | the same theorem, with the argument | (b) |
| p. 14 | [`pisot_salem_test`](MahlerEquations/ArticleI/Results.lean#L277) | the condition (PS) holds for some exponent exactly when no finite place contracts the point and every contracted conjugate is a root of unity times the point or its complex conjugate | [`mark_test`](development/extensions/CandidateI/Printed/Mark.lean#L111) | none |
| p. 35 | [`independence_from_density`](MahlerEquations/ArticleI/Results.lean#L354) | one pair (d, J) with enough density gives independence | [`independent_of_pairs`](development/extensions/CandidateI/Values/Density.lean#L233) | none |
| p. 54 | [`derivatives_symbols`](MahlerEquations/ArticleI/Results.lean#L552) | the functions obtained from a list by Euler derivatives and powers of the variable have symbols, with the union of the limiting supports | [`exists_symbols`](development/extensions/CandidateI/Trace/JetList.lean#L90) | none |
| p. 54 | [`derivatives_finite_trace`](MahlerEquations/ArticleI/Results.lean#L555) | if the trace at a prime is finite for a list, it is finite for that list of derivatives | [`finite_trace`](development/extensions/CandidateI/Trace/JetList.lean#L150) | none |
| p. 54 | [`ordinary_derivatives_of_finite_trace`](MahlerEquations/ArticleI/Results.lean#L558) | values of ordinary derivatives for a list with a finite trace | [`ordinary_derivatives`](development/extensions/CandidateI/Trace/Ordinary.lean#L348) | none |
| p. 54 | [`trace_of_derivative_symbols`](MahlerEquations/ArticleI/Results.lean#L462) | the traces are the same for the symbols of the Euler derivatives | [`trace_euler`](development/extensions/CandidateI/Direct/Section9.lean#L42) | none |
| p. 56 | [`three_bases`](MahlerEquations/ArticleI/Results.lean#L540) | the bases 6, 10, 15: no earlier criterion applies | [`three_bases_criteria`](development/extensions/CandidateI/Trace/ThreeBases.lean#L606) | none |
| p. 56 | [`products_of_all_but_one_prime`](MahlerEquations/ArticleI/Results.lean#L543) | the same for every set of three or more primes | [`products_but_one`](development/extensions/CandidateI/Trace/ThreeBases.lean#L678) | none |
| p. 79 | [`linear_rank_at_rational_points`](MahlerEquations/ArticleI/Results.lean#L623) | the remark after Theorem 13.4 on the dimension over the rational numbers | [`scalar_linear_rank`](development/extensions/CandidateI/Opening/ScalarRank.lean#L311) | (a) |
| p. 93 | [`composite_base`](MahlerEquations/ArticleI/Results.lean#L669) | the weight min(nu_2, nu_3) nu_5 nu_7 does not have the form (W) for any finite set of primes | [`composite_not_prime`](development/extensions/CandidateI/Sections/CompositeBase.lean#L57) | none |
| p. 104 | [`mahler_form`](MahlerEquations/ArticleI/Results.lean#L820) | the equation of every series of the class | [`mahler_form`](development/extensions/CandidateI/Sections/MahlerForm.lean#L34) | none |
| p. 104 | [`conjectureL_iff_conjectureC`](MahlerEquations/ArticleI/Results.lean#L823) | the last sentence, the equivalence of the two conjectures | [`conjectureL_iff_conjectureC`](development/extensions/CandidateI/Sections/MahlerForm.lean#L151) | none |
| p. 106 | [`three_halves_contracts`](MahlerEquations/ArticleI/Results.lean#L811) | 3/2 contracts only at 3 | [`threeHalves_contracts`](development/extensions/CandidateI/Values/Contracting.lean#L118) | none |
| p. 106 | [`two_thirds_contracts`](MahlerEquations/ArticleI/Results.lean#L814) | 2/3 contracts exactly at the real and the 2-adic places | [`twoThirds_contracts`](development/extensions/CandidateI/Values/Contracting.lean#L154) | none |
| p. 106 | [`three_prime_family`](MahlerEquations/ArticleI/Results.lean#L826) | the displayed assertions | [`three_prime_family`](development/extensions/CandidateI/Sections/ThreePrime.lean#L388) | none |
| p. 107 | [`three_prime_area`](MahlerEquations/ArticleI/Results.lean#L829) | reduced denominators and the area of the triangle | [`three_relative_area`](development/extensions/CandidateI/Sections/ThreePrimeMore.lean#L171) | none |
| p. 108 | [`infinite_trace`](MahlerEquations/ArticleI/Results.lean#L832) | an infinite trace has positive dimension | [`infinite_trace`](development/extensions/CandidateI/Sections/InfiniteTrace.lean#L37) | none |
| p. 108 | [`conjectureC_of_extension_of_evertse`](MahlerEquations/ArticleI/Results.lean#L841) | the open case (5) would give Conjecture C, with Evertse's theorem as a hypothesis | [`conjectureC_of_extension_of_evertse`](development/extensions/CandidateI/Sections/InfiniteTraceInputs.lean#L28) | (a) |

# Article II

## II.1. Abstract and introduction

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem Z.** A test on zeros | [`zero_test`](MahlerEquations/ArticleII/Main.lean#L784) | the whole statement | [`zero_test`](development/extensions/CandidateII/Zeros/Opening.lean#L326) | OpenAI library |
|  | [`zero_test_finite`](MahlerEquations/ArticleII/Results.lean#L87) | the test is finite, with an explicit bound for k | [`zero_test_finite`](development/extensions/CandidateII/Zeros/Stopping.lean#L244) | OpenAI library |
|  | [`zero_test_solution`](MahlerEquations/ArticleII/Results.lean#L90) | the solution exists | [`exists_solution`](development/extensions/CandidateII/Zeros/Opening.lean#L239) | none |
|  | [`zero_test_solution_unique`](MahlerEquations/ArticleII/Results.lean#L93) | the solution is unique among holomorphic functions | [`solution_unique`](development/extensions/CandidateII/Zeros/Opening.lean#L258) | none |
|  | [`zero_test_necessary`](MahlerEquations/ArticleII/Results.lean#L328) | a test on two zero sets, necessity | [`necessary`](development/article-two/Core/Return222.lean#L37) | none |
|  | [`zero_test_sufficient`](MahlerEquations/ArticleII/Results.lean#L331) | a test on two zero sets, sufficiency | [`sufficient`](development/article-two/Core/Return222.lean#L8) | none |
| **Conjecture L.** Lifting after dilation | not a provable statement | | | |
| **Corollary 1.1.** Two substitutions | [`universal_example_algebraicIndependent`](MahlerEquations/ArticleII/Main.lean#L125) = `corollary_1_1` | the whole statement | [`corollary_1_1`](development/extensions/CandidateII/Principal.lean#L128) | OpenAI library |
|  | [`universal_example_euler_derivatives`](MahlerEquations/ArticleII/Results.lean#L81) | the values of the derivatives `θ^j U`, as printed, for the power series solution | [`cor11_euler`](development/extensions/CandidateII/Bridge/Corollaries.lean#L134) | OpenAI library |
| **Corollary 1.2.** Different equations at one point | [`weighted_example_algebraicIndependent`](MahlerEquations/ArticleII/Main.lean#L143) = `corollary_1_2` | the whole statement | [`corollary_1_2`](development/extensions/CandidateII/Principal.lean#L146) | OpenAI library |
|  | [`weighted_example_euler_derivatives`](MahlerEquations/ArticleII/Results.lean#L84) | the same for the family `G_{c,e}`, with `θ^j` | [`cor12_euler`](development/extensions/CandidateII/Bridge/Corollaries.lean#L151) | OpenAI library |
| **Main Theorem.** Independence and rank at algebraic points | [`independence_with_pivot`](MahlerEquations/ArticleII/Main.lean#L274) = `main_theorem_independence` | independence | [`main_theorem_independence`](development/extensions/CandidateII/Principal.lean#L304) | OpenAI library |
|  | [`rank_and_ideal_without_pivot`](MahlerEquations/ArticleII/Main.lean#L298) = `main_theorem_rank` | rank at every point | [`main_theorem_rank`](development/extensions/CandidateII/Principal.lean#L329) | OpenAI library |
|  | [`rank_for_holomorphic_solutions`](MahlerEquations/ArticleII/Main.lean#L877) | rank at every point, for the holomorphic solutions | [`main_holomorphic_rank`](development/extensions/CandidateII/Bridge/HolomorphicMain.lean#L102) | OpenAI library |
|  | [`independence_for_holomorphic_solutions`](MahlerEquations/ArticleII/Main.lean#L848) | independence, for the holomorphic solutions | [`main_holomorphic`](development/extensions/CandidateII/Bridge/ParameterTaylor.lean#L512) | OpenAI library |
| **Example 1.3.** Two surviving paths with the same endpoint | [`one_letter_per_label`](MahlerEquations/ArticleII/Results.lean#L108) | one letter for each label is not enough | [`example_1_3`](development/extensions/CandidateII/Joint/LetterPerLabel.lean#L109) | OpenAI library |

## II.2. Local tests

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Proposition 2.1.** Local criterion | [`local_criterion`](MahlerEquations/ArticleII/Results.lean#L131) | Proposition 2.1, (K1)-(K3) from (R1)-(R3) | [`printed21`](development/article-two/Core/Printed174.lean#L34) | none |
|  | [`specialization_to_characteristic_zero`](MahlerEquations/ArticleII/Results.lean#L158) | the tests give (K1), (K2) and (K3) | [`printedK_of_tests`](development/extensions/CandidateII/Joint/PrintedLocal.lean#L157) | none |
| **Lemma 2.2.** Stable extensions of the rational function field | [`stable_extensions`](MahlerEquations/ArticleII/Results.lean#L134) | stable extensions of the rational function field | [`lemma22`](development/article-two/Core/Printed174.lean#L26) | none |
| **Proposition 2.3.** A finite divisor test | [`divisor_test`](MahlerEquations/ArticleII/Results.lean#L137) | a finite divisor test | [`prop23`](development/article-two/Core/Return176.lean#L10) | none |
| **Proposition 2.4.** Nonvanishing of the divisor classes | [`divisor_class_nonvanishing`](MahlerEquations/ArticleII/Main.lean#L383) = `proposition_2_4` | the whole statement | [`proposition_2_4`](development/extensions/CandidateII/Principal.lean#L415) | none |
|  | [`divisor_class_nonzero`](MahlerEquations/ArticleII/Results.lean#L140) | Proposition 2.4 (i) | [`nonzero_i`](development/extensions/CandidateII/Bridge/LocNonzero.lean#L251) | none |
|  | [`tests_iff_distinct`](MahlerEquations/ArticleII/Results.lean#L143) | (R1) reduces to distinct indices | [`tests_iff`](development/extensions/CandidateII/Bridge/LocNonzero.lean#L304) | none |
| **Example 2.5.** A soluble first equation | [`pair_example_residual_hypotheses`](MahlerEquations/ArticleII/Results.lean#L170) | the datum `q = 3`, `ℓ = 2`, `A = 1 - X`, `D = A (X³ - X)` satisfies the hypotheses of Section 1.2 | [`tests24`](development/article-two/Core/Soluble218.lean#L116) | none |
|  | [`pair_example_solvable`](MahlerEquations/ArticleII/Results.lean#L173) | the first equation of (R2)(a) has the solution `u = X` | [`soluble`](development/article-two/Core/Degree218.lean#L48) | none |
|  | [`pair_example_H1`](MahlerEquations/ArticleII/Results.lean#L176) | (H1) holds | [`example_2_5_H1`](development/extensions/CandidateII/Local/ExampleClauses.lean#L45) | none |
|  | [`pair_example_H3`](MahlerEquations/ArticleII/Results.lean#L179) | (H3) holds | [`example_2_5_H3`](development/extensions/CandidateII/Local/ExampleClauses.lean#L56) | none |
| **Proposition 2.6.** Independent polynomial inputs | [`independent_polynomials`](MahlerEquations/ArticleII/Results.lean#L146) | independent polynomial inputs | [`prop25`](development/article-two/Core/Return172.lean#L78) | none |
| **Example 2.7.** A nonperiodic root | [`nonperiodic_example_residual_hypotheses`](MahlerEquations/ArticleII/Results.lean#L182) | the datum `q = 4`, `ℓ = 5`, `A = X - 2`, `B = D = 1` satisfies the hypotheses of Section 1.2 | [`tests26`](development/article-two/Core/Nonperiod218.lean#L126) | none |
|  | [`nonperiodic_example_root`](MahlerEquations/ArticleII/Results.lean#L185) | the root `2` is not periodic, and the input `X` is the exception | [`control26`](development/article-two/Core/Example218.lean#L26) | none |
|  | [`nonperiodic_example_independence`](MahlerEquations/ArticleII/Results.lean#L188) | the values of the derivatives are algebraically independent at every point, without a condition on it | [`example26`](development/article-two/Core/Example218.lean#L12) | OpenAI library |
| **Lemma 2.8.** Testing proportionality on cycles | [`cycle_tests`](MahlerEquations/ArticleII/Results.lean#L149) | proportionality on cycles | [`finiteCycles`](development/article-two/Core/Cycle175.lean#L110) | none |
| **Proposition 2.9.** From cycles and poles to the residual tests | [`cycles_and_poles`](MahlerEquations/ArticleII/Results.lean#L152) | from cycles and poles to the residual tests | [`prop28`](development/article-two/Core/Return175.lean#L17) | none |
| **Corollary 2.10.** Specialization under the cycle and pole tests | [`specialization_under_cycle_tests`](MahlerEquations/ArticleII/Results.lean#L155) | specialization under the cycle and pole tests | [`cor29204`](development/article-two/Core/Apps204.lean#L11) | OpenAI library |
| **Example 2.11.** Two cubics on one cycle | [`cycle_example_residual_hypotheses`](MahlerEquations/ArticleII/Results.lean#L191) | the two cubics satisfy the hypotheses of Section 1.2 and not (H1) | [`example210`](development/article-two/Core/Example216.lean#L117) | none |
|  | [`cycle_example_not_distinct`](MahlerEquations/ArticleII/Results.lean#L194) | (H1) fails at the sites `m = m' = 1` | [`example_2_11_not_distinct`](development/extensions/CandidateII/Local/ExampleClauses.lean#L199) | none |
|  | [`cycle_example_H2`](MahlerEquations/ArticleII/Results.lean#L197) | (H2) holds | [`example_2_11_H2`](development/extensions/CandidateII/Local/ExampleClauses.lean#L208) | none |
|  | [`cycle_example_H3`](MahlerEquations/ArticleII/Results.lean#L200) | (H3) holds | [`example_2_11_H3`](development/extensions/CandidateII/Local/ExampleClauses.lean#L225) | none |

## II.3. Witt vectors

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Lemma 3.1.** Polynomials for the parameter nodes | [`parameter_polynomials`](MahlerEquations/ArticleII/Results.lean#L205) | polynomials for the parameter nodes | [`lemma31`](development/article-two/Core/Nodes120.lean#L166) | none |
| **Lemma 3.2.** Ghost components and reduction | [`witt_addition_integral`](MahlerEquations/ArticleII/Results.lean#L208) | ghost components, part (b): addition | [`add`](development/article-two/Core/Tri121.lean#L59) | none |
| **Lemma 3.3.** Degree bounds for the Witt map | [`map_size`](MahlerEquations/ArticleII/Results.lean#L223) | size of the map, with the choices in each block | [`map_size_each_block`](development/extensions/CandidateII/Local/SizeEachBlock.lean#L50) | none |
| **Lemma 3.4.** Triangular form of a Witt level | [`finite_map`](MahlerEquations/ArticleII/Results.lean#L226) | the maps are finite, after the change of coordinates | [`maps_finite_changed`](development/extensions/CandidateII/Local/MooreAutomorphism.lean#L434) | none |
|  | [`fibre_isomorphism`](MahlerEquations/ArticleII/Results.lean#L229) | the fibres, as polynomial maps | [`fibre_isomorphism_changed`](development/extensions/CandidateII/Local/MooreAutomorphism.lean#L441) | none |
| **Proposition 3.5.** Independence of the Witt coordinates | [`witt_coordinates`](MahlerEquations/ArticleII/Results.lean#L214) | independence of the Witt coordinates | [`witt_coordinates_independent`](development/extensions/CandidateII/Joint/PrintedLocal.lean#L182) | none |
| **Lemma 3.6.** Rigidity of the scalar operator | [`rigidity`](MahlerEquations/ArticleII/Results.lean#L232) | rigidity of left fractions of additive polynomials | [`rigidity_of_fractions`](development/extensions/CandidateII/Local/Rigidity.lean#L204) | none |
| **Lemma 3.7.** Bounded index under projection | [`bounded_index`](MahlerEquations/ArticleII/Results.lean#L235) | bounded index and density | [`bounded_index_dense`](development/extensions/CandidateII/Local/BoundedIndex.lean#L50) | none |
| **Lemma 3.8.** Witt subgroups with dense level-zero projection | [`witt_subgroups`](MahlerEquations/ArticleII/Results.lean#L211) | Witt subgroups with dense level-zero projection | [`wittSubgroup`](development/article-two/Core/WittConcrete.lean#L50) | none |
| **Lemma 3.9.** Scalar genericity | [`scalar_coordinates`](MahlerEquations/ArticleII/Results.lean#L217) | independence of the scalar coordinates | [`scalar_coordinates_independent`](development/extensions/CandidateII/Joint/PrintedLocal.lean#L200) | none |
| **Lemma 3.10.** Density of the kernels | [`kernels_dense`](MahlerEquations/ArticleII/Results.lean#L238) | density of the kernels, with the choices in each block | [`kernels_dense_each_block`](development/extensions/CandidateII/Local/EachBlock.lean#L416) | none |
| **Lemma 3.11.** Translation of the locus | [`locus_translate`](MahlerEquations/ArticleII/Results.lean#L241) | translation of the locus | [`translate_each_block`](development/extensions/CandidateII/Local/EachBlock.lean#L333) | none |
| **Corollary 3.12.** Contact in characteristic zero | [`contact_in_characteristic_zero`](MahlerEquations/ArticleII/Results.lean#L220) | order of contact, polynomial in the logarithms of the degree and the height | [`contact_in_characteristic_zero`](development/extensions/CandidateII/Joint/PrintedLocal.lean#L307) | OpenAI library |

## II.4. Specialization

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Proposition 4.1.** Specialization for a growing family | [`specialization_criterion`](MahlerEquations/ArticleII/Results.lean#L255) | specialization for a growing family | [`specialization_criterion`](development/extensions/CandidateII/Local/Criterion.lean#L203) | OpenAI library |
|  | [`specialization_common_disc`](MahlerEquations/ArticleII/Results.lean#L258) | the series converge on a common disc | [`common_disc`](development/extensions/CandidateII/Local/Criterion.lean#L175) | none |
| **Lemma 4.2.** A short multiple at the chosen point | [`short_multiple`](MahlerEquations/ArticleII/Results.lean#L246) | a short multiple at the chosen point | [`lemma42`](development/article-two/Core/Scale211.lean#L160) | none |
| **Lemma 4.3.** Heights under affine transport | [`heights_under_transport`](MahlerEquations/ArticleII/Results.lean#L249) | heights under affine transport | [`lemma43`](development/article-two/Core/Clearing208.lean#L86) | none |
| **Lemma 4.4.** Affine elimination | [`affine_elimination`](MahlerEquations/ArticleII/Results.lean#L252) | affine elimination | [`affine_elimination`](development/common/Common/Degree.lean#L128) | none |
| **Remark 4.5.** Other contracting places | [`main_theorem_at_finite_place`](MahlerEquations/ArticleII/Main.lean#L337) = `remark_4_5_finite` | the whole statement | [`remark_4_5_finite`](development/extensions/CandidateII/Principal.lean#L368) | OpenAI library |

## II.5. Consequences

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Corollary 5.1.** Lifting within the observed system | [`lifting_of_relations`](MahlerEquations/ArticleII/Main.lean#L429) = `corollary_5_1` | the whole statement | [`corollary_5_1`](development/extensions/CandidateII/Principal.lean#L463) | OpenAI library |
|  | [`lifting_of_relations_at_finite_place`](MahlerEquations/ArticleII/Main.lean#L461) = `corollary_5_1_finite` | the whole statement | [`corollary_5_1_finite`](development/extensions/CandidateII/Principal.lean#L500) | OpenAI library |
| **Corollary 5.2.** Differential independence | [`functions_algebraicIndependent`](MahlerEquations/ArticleII/Main.lean#L506) = `corollary_5_2` | the whole statement | [`corollary_5_2`](development/extensions/CandidateII/Principal.lean#L550) | OpenAI library |
|  | [`hypertranscendental`](MahlerEquations/ArticleII/Main.lean#L528) = `corollary_5_2_hypertranscendental` | last sentence | [`corollary_5_2_hypertranscendental`](development/extensions/CandidateII/Principal.lean#L572) | OpenAI library |
| **Proposition 5.3.** Labels for a composite base | [`composite_labels_values`](MahlerEquations/ArticleII/Results.lean#L263) | labels for a composite base, values | [`values`](development/article-two/Core/Independent261.lean#L56) | OpenAI library |
|  | [`composite_labels`](MahlerEquations/ArticleII/Results.lean#L287) | composite labels, one index | [`labels_one_index`](development/extensions/CandidateII/Joint/CompositeLabels.lean#L249) | OpenAI library |
|  | [`composite_labels_several_indices`](MahlerEquations/ArticleII/Results.lean#L290) | composite labels, several indices | [`labels_several_indices`](development/extensions/CandidateII/Joint/CompositeLabels.lean#L285) | OpenAI library |
|  | [`composite_labels_all_powers`](MahlerEquations/ArticleII/Results.lean#L293) | the rank at all positive powers | [`rank_at_all_positive_powers`](development/extensions/CandidateII/Joint/CompositeLabels.lean#L314) | OpenAI library |
| **Example 5.4.** Failure of the separation test | [`separation_fails`](MahlerEquations/ArticleII/Results.lean#L296) | the separation of the orbits fails | [`separation_fails`](development/extensions/CandidateII/Joint/OrbitsAndFailures.lean#L133) | none |
| **Corollary 5.5.** Orbits of a single base | [`orbits_of_one_base`](MahlerEquations/ArticleII/Results.lean#L266) | orbits of a single base | [`orbit`](development/article-two/Core/Dichotomy271.lean#L40) | OpenAI library |
|  | [`no_one_base_equation`](MahlerEquations/ArticleII/Results.lean#L299) | no equation in one base | [`no_one_base_equation`](development/extensions/CandidateII/Joint/OrbitsAndFailures.lean#L56) | OpenAI library |
| **Theorem 5.6.** Mixed weights | [`mixed_weights`](MahlerEquations/ArticleII/Main.lean#L575) = `theorem_5_6_infinite` | the whole statement | [`theorem_5_6_infinite`](development/extensions/CandidateII/Principal.lean#L621) | OpenAI library |
|  | [`mixed_weights_at_finite_place`](MahlerEquations/ArticleII/Main.lean#L615) = `theorem_5_6_finite` | the whole statement | [`theorem_5_6_finite`](development/extensions/CandidateII/Principal.lean#L663) | OpenAI library |
|  | [`constant_family_values`](MahlerEquations/ArticleII/Results.lean#L269) | Theorem 5.6 (ii), the constant family alone | [`constants_complex`](development/extensions/CandidateII/Mixed/Constants56.lean#L46) | OpenAI library |
| **Remark 5.7.** Scope of the theorem | [`word_dilations_face_condition`](MahlerEquations/ArticleII/Results.lean#L314) | the sentences on the words in the substitutions and the condition on their dilations | [`words_face_condition`](development/extensions/CandidateII/Local/Words.lean#L26) | none |
| **Lemma 5.8.** Divided differences | [`divided_differences`](MahlerEquations/ArticleII/Results.lean#L272) | Lemma 5.8 (a) | [`integral_divided_differences`](development/extensions/CandidateII/Mixed/Integrality.lean#L159) | none |
| **Lemma 5.9.** A first scalar dependence | [`first_dependence`](MahlerEquations/ArticleII/Results.lean#L302) | the first dependence, for the finite system of the text | [`finite_actual_dependence`](development/extensions/CandidateII/Joint/FiniteDependence.lean#L328) | none |
| **Lemma 5.10.** Genericity of the constant system | [`constant_system_generic`](MahlerEquations/ArticleII/Results.lean#L275) | genericity of the constant system | [`const_witt_generic`](development/extensions/CandidateII/Mixed/ConstLevels.lean#L481) | none |
| **Lemma 5.11.** Joint genericity | [`joint_coordinates`](MahlerEquations/ArticleII/Results.lean#L284) | joint independence with the constant system | [`joint_coordinates_independent`](development/extensions/CandidateII/Joint/PrintedJoint.lean#L173) | none |
| **Lemma 5.12.** Independence of the divided differences | [`transport`](MahlerEquations/ArticleII/Results.lean#L278) | Lemma 5.12 in the complex embedding | [`transport_complex`](development/extensions/CandidateII/Mixed/Main56.lean#L59) | OpenAI library |
|  | [`transport_at_finite_place`](MahlerEquations/ArticleII/Results.lean#L281) | Lemma 5.12 at a finite place | [`transport_finite`](development/extensions/CandidateII/Mixed/Main56.lean#L74) | OpenAI library |
| **Corollary 5.13.** A longer test for the second parameter | [`longer_test_complex`](MahlerEquations/ArticleII/Results.lean#L305) | the longer test, complex places | [`corollary_5_13_complex`](development/extensions/CandidateII/Joint/LongMain.lean#L171) | OpenAI library |
|  | [`longer_test_finite`](MahlerEquations/ArticleII/Results.lean#L308) | the longer test, finite places | [`corollary_5_13_finite`](development/extensions/CandidateII/Joint/LongMain.lean#L206) | OpenAI library |
| **Example 5.14.** An obstruction in the third equation | [`third_equation`](MahlerEquations/ArticleII/Results.lean#L311) | the example for the third equation | [`example_5_14`](development/extensions/CandidateII/Joint/ThirdEquationValues.lean#L51) | OpenAI library |

## II.6. Exceptional values and loss of rank

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem 6.1.** Uniform depth | [`uniform_depth`](MahlerEquations/ArticleII/Results.lean#L319) | uniform depth | [`theorem61`](development/article-two/Core/Depth228.lean#L50) | none |
|  | [`uniform_depth_printed`](MahlerEquations/ArticleII/Results.lean#L334) | one depth for all labels, with the printed bound and every order of differentiation | [`uniform_depth`](development/extensions/CandidateII/Zeros/UniformDepth.lean#L137) | none |
| **Theorem 6.2.** A criterion for algebraic values | [`algebraic_value_criterion`](MahlerEquations/ArticleII/Results.lean#L322) | a criterion for algebraic values | [`direct`](development/article-two/Core/Direct230.lean#L24) | none |
| **Corollary 6.3.** Total loss of rank | [`total_loss`](MahlerEquations/ArticleII/Results.lean#L325) | total loss of rank | [`loss`](development/article-two/Core/Total226.lean#L19) | none |
|  | [`total_loss_of_rank`](MahlerEquations/ArticleII/Results.lean#L337) | total loss of rank, with the printed series | [`corollary_6_3`](development/extensions/CandidateII/Zeros/LossSeries.lean#L74) | none |
| **Corollary 6.4.** A test on two zero sets | [`two_zero_sets`](MahlerEquations/ArticleII/Results.lean#L343) | the test on two zero sets in the setting of Section 6 | [`corollary_6_4`](development/extensions/CandidateII/Zeros/Stopping.lean#L205) | none |
| **Proposition 6.5.** Exceptional points for all labels | [`exceptional_points`](MahlerEquations/ArticleII/Results.lean#L340) | exceptional points for all labels (without the word computable) | [`proposition_6_5`](development/extensions/CandidateII/Zeros/Centres.lean#L266) | OpenAI library |

## II.A. A uniform multiplicity estimate

| Printed statement | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| **Theorem A.1.** Multiplicity estimate | [`multiplicity_estimate`](MahlerEquations/ArticleII/Main.lean#L705) = `theorem_A_1` | the bound (A.1) | [`theorem_A_1`](development/extensions/CandidateII/Principal.lean#L755) | OpenAI library |
|  | [`multiplicity_estimate_logarithmic`](MahlerEquations/ArticleII/Main.lean#L743) = `theorem_A_1_logarithmic` | the logarithmic bound uniform in the dimension | [`theorem_A_1_logarithmic`](development/extensions/CandidateII/Principal.lean#L796) | OpenAI library |
| **Lemma A.2.** Comparison under the power map | [`power_map_comparison`](MahlerEquations/ArticleII/Results.lean#L348) | comparison under the power map | [`compareStatement`](development/article-two/AppendixA/Compare/Statement.lean#L20) | OpenAI library |
| **Lemma A.3.** Finite projection of a graph | [`finite_projection`](MahlerEquations/ArticleII/Results.lean#L351) | finite projection of a graph | [`projection`](development/article-two/StableII/Projection.lean#L77) | OpenAI library |
| **Lemma A.4.** Cutting with a prescribed order | [`cutting`](MahlerEquations/ArticleII/Results.lean#L354) | cutting with a prescribed order | [`cutHT`](development/article-two/StableII/Cut.lean#L33) | OpenAI library |
| **Lemma A.5.** Bounds for the Hilbert function | [`hilbert_upper`](MahlerEquations/ArticleII/Results.lean#L357) | upper bound for the Hilbert function | [`hilbertUpper`](development/article-two/AppendixA/HilbertUpper/Upper.lean#L173) | OpenAI library |
|  | [`hilbert_lower`](MahlerEquations/ArticleII/Results.lean#L360) | lower bound | [`hilbertLower`](development/article-two/AppendixA/HilbertLower/Lower.lean#L98) | OpenAI library |
| **Lemma A.6.** Separation at a bounded degree | [`separation`](MahlerEquations/ArticleII/Results.lean#L363) | separation at a bounded degree | [`separation`](development/article-two/Core/Apps187.lean#L28) | OpenAI library |

## Article II: statements of the text without a number

| Place | Lean statement | Content | Proof | Uses |
|---|---|---|---|---|
| Abstract, first statement | [`opening_series_algebraicIndependent`](MahlerEquations/ArticleII/Main.lean#L103) = `abstract_statement` | the whole statement | [`abstract_statement`](development/extensions/CandidateII/Principal.lean#L105) | OpenAI library |
| The equation (1.2) | [`solves_iff`](MahlerEquations/ArticleII/Main.lean#L174) = `equation_1_2` | the whole statement | [`equation_1_2`](development/extensions/CandidateII/Principal.lean#L177) | none |
| The hypotheses of Section 1.2 | [`residual_hypotheses_iff`](MahlerEquations/ArticleII/Main.lean#L192) = `hypotheses_1_2` | the whole statement | [`hypotheses_1_2`](development/extensions/CandidateII/Principal.lean#L222) | none |
| The pivot condition (1.3) | [`pivot_iff`](MahlerEquations/ArticleII/Main.lean#L218) = `pivot_1_3` | the whole statement | [`pivot_1_3`](development/extensions/CandidateII/Principal.lean#L248) | none |
| Vertices | [`vertex_iff`](MahlerEquations/ArticleII/Main.lean#L226) = `vertex_def` | the whole statement | [`vertex_def`](development/extensions/CandidateII/Principal.lean#L256) | none |
| The observed numbers | [`value_iff`](MahlerEquations/ArticleII/Main.lean#L235) = `value_def` | the whole statement | [`value_def`](development/extensions/CandidateII/Principal.lean#L265) | none |
| The observed numbers at any place | [`value_at_place_iff`](MahlerEquations/ArticleII/Main.lean#L245) = `value_def_place` | the whole statement | [`value_def_place`](development/extensions/CandidateII/Principal.lean#L275) | none |
| The rational functions regular at `0` and at `α` | [`regular_value_iff`](MahlerEquations/ArticleII/Main.lean#L413) = `reg_def` | the whole statement | [`reg_def`](development/extensions/CandidateII/Principal.lean#L447) | none |
| The constant equations of Theorem 5.6 | [`constant_weight_equation`](MahlerEquations/ArticleII/Main.lean#L557) = `equation_of_W` | the whole statement | [`equation_of_W`](development/extensions/CandidateII/Principal.lean#L602) | none |
| The example of Section 1.6 | [`mixed_example_algebraicIndependent`](MahlerEquations/ArticleII/Main.lean#L660) = `example_1_6` | the whole statement | [`example_1_6`](development/extensions/CandidateII/Principal.lean#L710) | OpenAI library |
| The ranks (1.7) and the last statement of the example of Section 1.6 | [`mixed_example_ranks`](MahlerEquations/ArticleII/Main.lean#L677) = `example_1_6_ranks` | the whole statement | [`example_1_6_ranks`](development/extensions/CandidateII/Principal.lean#L727) | OpenAI library |
| The holomorphic solution of (1.2) | [`holomorphic_solution_iff`](MahlerEquations/ArticleII/Main.lean#L814) | the whole statement | [`HolomorphicSolution`](development/extensions/CandidateII/Bridge/ParameterTaylor.lean#L173) | none |
| Only holomorphy in `z` is assumed | [`holomorphic_solution_iff_at_fixed_parameters`](MahlerEquations/ArticleII/Main.lean#L828) | the whole statement | [`of_pointwise`](development/extensions/CandidateII/Bridge/HolomorphicMain.lean#L83) | none |
| p. 2 | [`theorem_Z`](MahlerEquations/ArticleII/Results.lean#L96) | Theorem Z, the statement of `zero_test` in `Main.lean` | [`zero_test`](development/extensions/CandidateII/Zeros/Opening.lean#L326) | OpenAI library |
| p. 2 | [`unique_solution`](MahlerEquations/ArticleII/Results.lean#L99) | the equation has one solution in zK[[z]], holomorphic on the disc | [`general_equation`](development/extensions/CandidateII/Opening/Solution.lean#L351) | none |
| p. 4 | [`holomorphic_solution_exists`](MahlerEquations/ArticleII/Results.lean#L111) | the solution of (1.2) that is holomorphic in `z` and in the parameters together exists, for all complex parameters | [`exists_holomorphicSolution`](development/extensions/CandidateII/Bridge/HolomorphicExists.lean#L381) | none |
| p. 4 | [`holomorphic_solution_unique`](MahlerEquations/ArticleII/Results.lean#L114) | that solution is unique among the jointly holomorphic ones around the same node | [`unique`](development/extensions/CandidateII/Bridge/HolomorphicExists.lean#L416) | none |
| p. 4 | [`solution_as_sum_over_words`](MahlerEquations/ArticleII/Results.lean#L117) | the solution is the sum of the absolutely convergent series over the words in the substitutions | [`word_expansion`](development/extensions/CandidateII/Bridge/Words.lean#L244) | none |
| p. 4 | [`word_terms_bound`](MahlerEquations/ArticleII/Results.lean#L120) | the terms of length `k` have absolute sum at most `C₀^(k+1) r₀^(q^k)`, uniformly on compact sets of parameters | [`word_bound`](development/extensions/CandidateII/Bridge/Words.lean#L262) | none |
| p. 4 | [`solution_unique_at_fixed_parameters`](MahlerEquations/ArticleII/Results.lean#L123) | for fixed `v, w` the solution is unique among the functions that are holomorphic in `z` | [`unique_at_parameters`](development/extensions/CandidateII/Bridge/HolomorphicMain.lean#L39) | none |
| p. 4 | [`value_of_holomorphic_solution`](MahlerEquations/ArticleII/Results.lean#L126) | the numbers of the Main Theorem are the values of the Euler derivatives of its Taylor coefficients `F^{[r,s]}` in the parameters | [`valAt_eq`](development/extensions/CandidateII/Bridge/ParameterTaylor.lean#L498) | none |
| p. 6 | [`worked_determinant`](MahlerEquations/ArticleII/Results.lean#L102) | the determinant of the worked example | [`worked_determinant`](development/extensions/CandidateII/Opening/Worked.lean#L49) | none |
| p. 7 | [`worked_example`](MahlerEquations/ArticleII/Results.lean#L105) | independent functions and an affine relation at -1/2 | [`worked_functions_and_values`](development/extensions/CandidateII/Opening/Worked.lean#L198) | OpenAI library |
| p. 13 | [`finite_test_R2a`](MahlerEquations/ArticleII/Results.lean#L161) | the residual test (R2)(a) is a finite linear system | [`R2a_finite`](development/extensions/CandidateII/Local/ResidualTests.lean#L713) | none |
| p. 13 | [`finite_test_R2b`](MahlerEquations/ArticleII/Results.lean#L164) | the residual test (R2)(b) is a finite set of linear systems | [`R2b_finite`](development/extensions/CandidateII/Local/ResidualTests.lean#L607) | none |
| p. 13 | [`finite_test_R3`](MahlerEquations/ArticleII/Results.lean#L167) | the matrix criterion for the residual test (R3) | [`R3_matrix`](development/extensions/CandidateII/Local/ResidualMatrix.lean#L673) | none |

## Names of earlier versions

They still work, and Lean shows the present name.

| Earlier name | Present name |
|---|---|
| [`dim_iff_lcm`](MahlerEquations/ArticleI/OldNames.lean#L15) | `span_eq_span_lcm` |
| [`dim_iff_equations`](MahlerEquations/ArticleI/OldNames.lean#L17) | `dim_of_equations` |
| [`evertseCorollary_iff`](MahlerEquations/ArticleI/OldNames.lean#L21) | the class `ExternalInput.Evertse` |
| [`logarithmBound_iff`](MahlerEquations/ArticleI/OldNames.lean#L25) | the class `ExternalInput.Logarithms` |
| [`finite_trace_linear_bound_unconditional`](MahlerEquations/ArticleI/Supplement.lean#L199), in `Supplement.lean` | `Supplement.finite_trace_linear_bound` |

## The supplement of Article I

[`Supplement.lean`](MahlerEquations/ArticleI/Supplement.lean) proves the two published inputs, [`evertseCorollary`](MahlerEquations/ArticleI/Supplement.lean#L37) and [`logarithmBound`](MahlerEquations/ArticleI/Supplement.lean#L54), from the libraries of `third_party/`, and repeats without them the principal theorems that use an input:

* [`rank_preservation`](MahlerEquations/ArticleI/Supplement.lean#L140)
* [`symbols_values_of_pisot_salem`](MahlerEquations/ArticleI/Supplement.lean#L143)
* [`symbols_values_at_common_place`](MahlerEquations/ArticleI/Supplement.lean#L146)
* [`symbols_values_of_strict_cover`](MahlerEquations/ArticleI/Supplement.lean#L149)
* [`lower_bound_of_strict_cover`](MahlerEquations/ArticleI/Supplement.lean#L152)
* [`finite_trace_theorem`](MahlerEquations/ArticleI/Supplement.lean#L155)
* [`finite_trace_linear_bound`](MahlerEquations/ArticleI/Supplement.lean#L158)
* [`polynomial_seed_values`](MahlerEquations/ArticleI/Supplement.lean#L162)
* [`polynomial_seed_lower_bound`](MahlerEquations/ArticleI/Supplement.lean#L165)
* [`three_prime_series_transcendental`](MahlerEquations/ArticleI/Supplement.lean#L168)
* [`polynomial_seed_values_at_place`](MahlerEquations/ArticleI/Supplement.lean#L171)
* [`polynomial_seed_lower_bound_at_place`](MahlerEquations/ArticleI/Supplement.lean#L174)
* [`common_place_of_contracting_place`](MahlerEquations/ArticleI/Supplement.lean#L177)
* [`rank_preservation_case_two`](MahlerEquations/ArticleI/Supplement.lean#L182)
* [`rank_preservation_case_three`](MahlerEquations/ArticleI/Supplement.lean#L185)
* [`infinite_prime_sets`](MahlerEquations/ArticleI/Supplement.lean#L188)
* [`finite_trace_three_assertions`](MahlerEquations/ArticleI/Supplement.lean#L191)
* [`band_independence_at_place`](MahlerEquations/ArticleI/Supplement.lean#L194)
