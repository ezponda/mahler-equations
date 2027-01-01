# Historical coverage baseline

**Scope.** These tables and the TSV files in `coverage/` compare an earlier Lean layer (`bea46f7`) to the reading copies. They understate subsequent progress. The exact reconciliation for the present package is pending. Do not quote the totals as current verification results. Use the [source index](INDEX.md) for the available Lean declarations.


One row per numbered statement. A statement is **proved** only if each of its parts is. The comparison of a formal statement with the printed one was made by reading; Lean does not check it. The full table, one row for each printed claim with the declarations and the differences, is in `coverage/`.

## Article I

Statements and separately numbered parts: **138 of 224** proved, 50 in part, 6 under a named hypothesis, 27 not formalized, 3 not provable statements (conjectures, conventions). Counting also the assertions made in the text and the steps of the longest proof: 183 of 356.

| Statement | Label | Status | Public names in `Results.lean` |
|---|---|---|---|
| Conjecture C | `conjC` | not formalized |  |
| Theorem A | `toc:rank` | proved | `rank_preservation_of_inputs`, `rank_preservation_two_directions`, `rank_preservation_two_directions_at_place`, `rank_preservation_pisot_salem`, `rank_preservation_polynomial`, `rank_preservation_polynomial_at_place`, `pisot_salem_integer_reciprocal`, `pisot_salem_sqrt_two` |
| Theorem B | `valrank` | proved |  |
| Corollary 1.1 | `valuation` | proved |  |
| Corollary 1.2 | `smoothlambert` | proved |  |
| Theorem 2.1 | `main` | proved | `symbols_values_of_pisot_salem_of_evertse`, `symbols_values_at_common_place_of_evertse` |
| Theorem 2.1 | `mark` | proved in part |  |
| Remark 2.2 | `singleplace` | not formalized |  |
| Corollary 2.3 | `scalar` | proved | `scalar_values_at_place`, `scalar_rational_iff`, `scalar_functional_transcendental` |
| Lemma 2.4 | `affine` | proved | `affine_elimination` |
| Corollary 2.5 | `liftdegree` | proved | `lifting_without_degree_increase` |
| Corollary 2.6 | `homlift` | proved | `homogeneous_lifting` |
| Corollary 2.7 | `jetcor` | proved | `euler_derivatives_rank_and_ideal`, `ordinary_derivatives_rank` |
| Theorem 2.8 | `face` | proved in part | `face_criterion` |
| Remark 2.9 | `coprimei` | proved in part |  |
| Lemma 3.1 | `seed` | proved in part | `seed_expansion_unique` |
| Lemma 3.2 | `ratcriterion` | proved in part |  |
| Lemma 3.3 | `ev` | proved | `minimal_sums` |
| Lemma 4.1 | `gaplemma` | proved | `taylor_gap`, `taylor_gap_ultrametric`, `product_formula_gap` |
| Theorem 5.1 | `fixedorder` | proved | `order_of_contact` |
| Proposition 5.2 | `fixedspace` | proved | `order_of_contact_fixed_space` |
| Lemma 5.3 | `edgedetection` | proved in part |  |
| Lemma 5.4 | `polecheck` | proved in part |  |
| Lemma 5.5 | `incrementtests` | proved in part |  |
| Lemma 5.6 | `onestepfixed` | proved in part | `one_elimination_step_zero_slope` |
| Lemma 5.7 | `stab` | not formalized |  |
| Lemma 5.8 | `rotcopies` | proved in part |  |
| Lemma 5.9 | `simelim` | proved in part |  |
| Lemma 5.10 | `rotatedelim` | proved in part |  |
| Lemma 6.1 | `shortmultiple` | proved in part |  |
| Lemma 6.2 | `transfer` | proved in part |  |
| Theorem 6.3 | `paircones` | proved in part | `symbols_values_of_strict_cover_of_evertse` |
| Remark 6.4 | `covercost` | not formalized |  |
| Lemma 7.1 | `score` | proved in part |  |
| Lemma 7.2 | `area` | proved in part |  |
| Lemma 7.3 | `anglestage` | proved in part |  |
| Lemma 7.4 | `rayminors` | proved in part |  |
| Theorem 8.1 | `localbound` | proved | `lower_bound_of_strict_cover_of_evertse` |
| Remark 8.2 | `eff:remark` | not a provable statement |  |
| Corollary 8.3 | `twodirections` | proved | `two_exponent_directions` |
| Lemma 8.4 | `width` | proved | `width_mul`, `exponent_span_of_dvd` |
| Proposition 8.5 | `diffspan` | proved | `exponent_span_of_solution` |
| Proposition 8.6 | `twoforms` | proved | `dim_iff_lcm`, `dim_iff_two_base_operator`, `dim_iff_equations` |
| Remark 8.7 | `fourconditions` | proved in part |  |
| Remark 8.8 | `twobases` | proved in part | `two_base_operator_example`, `not_two_dilations` |
| Lemma 9.1 | `thininv` | proved | `limiting_support_sup`, `limiting_support_of_classes` |
| Theorem 9.2 | `thin` | proved | `finite_trace_ac`, `finite_trace_linear_bound_of_evertse`, `finite_trace_linear_bound_unconditional` |
| Theorem 9.2 | `` | proved |  |
| Proposition 9.3 | `thintest` | proved in part | `trace_finite_of_rays`, `trace_finite_of_restriction` |
| Remark 9.4 | `thinscope` | proved in part |  |
| Corollary 9.5 | `steps` | proved | `several_bases`, `example_six_ten_fifteen` |
| Lemma 9.6 | `thinfam` | proved | `families_of_regions` |
| Lemma 9.7 | `thinnr` | proved under a named hypothesis |  |
| Lemma 9.8 | `thinphase` | proved | `simultaneous_phases` |
| Lemma 9.9 | `thinpack` | proved in part |  |
| Lemma 9.10 | `thincomp` | proved in part |  |
| Lemma 9.11 | `thinpet` | proved | `linear_pluennecke`, `linear_pluennecke_lower` |
| Proposition 9.12 | `thinrank` | proved in part |  |
| Lemma 9.13 | `thintransfer` | proved in part |  |
| Lemma 9.14 | `thintiming` | proved | `nested_scales`, `nested_scales_persist` |
| Remark 9.15 | `thineff` | proved in part |  |
| Theorem 10.1 | `descent` | proved |  |
| Lemma 10.2 | `rationalband` | proved | `rational_operators_band` |
| Lemma 10.3 | `prefixlemma` | proved | `prefix_estimate` |
| Lemma 11.1 | `carry` | proved in part |  |
| Lemma 11.2 | `signedlemma` | proved in part |  |
| Lemma 12.1 | `detectrow` | proved in part |  |
| Lemma 13.1 | `onestep` | proved in part |  |
| Lemma 13.2 | `rotclasses` | proved | `rotation_of_classes` |
| Corollary 13.3 | `markedbound` | not formalized |  |
| Theorem 13.4 | `scalarcells` | proved |  |
| Theorem 14.1 | `sp:t` | proved in part | `three_prime_series_transcendental_of_logarithms`, `polynomial_seed_values_of_logarithms`, `polynomial_seed_lower_bound_of_logarithms`, `polynomial_seed_measure` |
| Lemma 14.2 | `sp:mod` | proved | `small_exponent_moduli`, `small_exponent_residues` |
| Lemma 14.3 | `sp:contact` | proved in part |  |
| Corollary 14.4 | `sp:finite` | proved | `polynomial_seed_values_at_place_of_logarithms`, `polynomial_seed_lower_bound_at_place_of_logarithms` |
| Corollary 15.1 | `coprimebases` | proved | `pairwise_coprime_bases` |
| Lemma 15.2 | `valperiod` | proved | `periodicity_test` |
| Lemma 15.3 | `valcontact` | proved | `uniform_contact` |
| Corollary 15.4 | `valfinite` | proved | `valuation_weights_finite_place` |
| Proposition 16.1 | `grid:convex` | proved | `convex_regions`, `convex_regions_functions` |
| Corollary 16.2 | `firstpowers` | proved in part | `first_powers_polynomial_seed`, `first_powers_finite_trace` |
| Lemma 16.3 | `privfactors` | proved in part |  |
| Corollary 16.4 | `rectangle` | proved | `rectangle_functions`, `rectangle_values` |
| Proposition 16.5 | `orbitcriterion` | proved in part | `orbit_relation`, `orbit_converse` |
| Remark 16.6 | `one` | not formalized |  |
| Lemma 16.7 | `rotdiff` | proved in part | `rotated_differences` |
| Corollary 16.8 | `movedpoints` | proved in part | `moved_points_one`, `moved_points_complex`, `moved_points_opposite` |
| Corollary 16.9 | `movedjoint` | not formalized |  |
| Corollary 16.10 | `valrotations` | not formalized |  |
| Corollary 16.11 | `app:weightder` | not formalized |  |
| Corollary 16.12 | `jointseeds` | not formalized |  |
| Proposition 17.1 | `equivCL` | proved | `rank_iff_lifting` |
| Proposition 17.2 | `bandfailure` | not formalized |  |
| Corollary 17.3 | `singleorbit` | proved in part | `common_place_of_contracting_place_of_evertse`, `common_place_any_field` |

### Article I: what is missing

| Statement | Part | Status | What is missing |
|---|---|---|---|
| Conjecture C | 02 | not formalized | Optional lemma: ∀ S I f α, (∀ i, SolutionOn S (f i)) → InDisc α → Values f α y → trdeg K (adjoin K (range y)) ≤ classRank f, from ArticleI.converges, regularAt and a class basis (as in I4Base.Operators.generatorEquality). |
| Theorem 2.1 | test | in part | The converse (a common multiple of the orders of the rotations and the extension of embeddings from Q(beta_e) to Q(alpha)) is not formalized. |
| Remark 2.2 | whole | not formalized | unchanged |
| Remark 2.2 | 1 | not formalized | unchanged |
| Remark 2.2 | 2 | not formalized | unchanged |
| Theorem 2.8 | compare | in part | unchanged |
| Theorem 2.8 | examples | not formalized | unchanged |
| Remark 2.9 | whole | in part | the Lean statement (BetaI.TwoBases.faceLocalAtPlace) starts from the presentation of the series (Family) and writes the bases as exponent vectors over S, as Theorem 2.8 (I:face) and Theorem 8.1 (I:localbound:face); the equivalence with the printed hypotheses is not proved in Lean (an internal review, finding F1) |
| Lemma 3.1 | criterion | in part | ArticleI.primitiveCriterion gives the existence criterion; the uniqueness of the solution and the formula F = F_{(A_Theta/P)} are not in its type |
| Lemma 3.1 | existence | in part | ArticleI.finiteExpression assumes R in seedSpace; the referee points to ArticleI.rationalSeedSpace (AllowedRHS f -> f in seedSpace); the composition and the comparison of AllowedRHS with the printed hypotheses (regular at 0, R(0) = 0, finite poles roots of unity) are not done |
| Lemma 3.2 | whole | in part | Prove the bridge to the printed statement in Lean. |
| Lemma 5.3 | whole | in part | unchanged |
| Lemma 5.4 | whole | in part | unchanged |
| Lemma 5.5 | whole | in part | wording only |
| Lemma 5.5 | printed quantifiers | in part | The setting is the stable one (one operator 1 - X_p U with the cone and FastList conditions), not the printed list f_* of largest slope sigma with the support estimate (SE). |
| Lemma 5.6 | excluding invariance | not formalized | unchanged |
| Lemma 5.6 | whole | in part | unchanged |
| Lemma 5.7 | whole | not formalized | none needed; if wanted, a Mathlib-style lemma: for a decreasing sequence U_n of finite unions of submodules of a finite-dimensional space over an infinite field, ∃ N, ∀ n ≥ N, U_n = U_N. |
| Lemma 5.8 | whole | in part | Prove the bridge to the printed statement in Lean. |
| Lemma 5.9 | whole | in part | none required. I rechecked the printed count by hand: L-R=k-r... with L=r(k-1), R=k(r-1), L-R=k-r=t+a; columns/rows >= (l/L)^{t+a}/(d^{2t}(2kld)^a) = (2kLd)^r >= 4 for l=2kL^2d^3, and (H+1)·columns > (2H+1)·rows. No error found. |
| Lemma 5.10 | whole | in part | unchanged |
| Lemma 6.1 | whole | in part | I4Contacto.shortMultiple is an abstract pigeonhole over an integral domain T with m free integer coordinates; its identification with the printed count (cofactor V of degree <= d-u with integer coordinates in a fixed Q-basis of E) was checked by hand; ArticleI.collision is another pigeonhole lemma, not a bridge |
| Lemma 6.2 | whole | in part | Restate transfer51 with A chosen before rho: exists s, for all L containing s and every place (eta, Extension), exists A >= 0 such that for all rho with 0 <= rho and [L:Q] rho < r/2 the rest holds. The proof gives A = priceRate Z rho = log Z + rho with Z depending only on L (I4ContactoPoint.pointTransfer), so A <= log Z + r/(2[L:Q]) works for all rho; this restatement is not in Lean. Also open: the printed range J > 4(C_d+1) (Lean: exists J0, for all J >= J0) and fields E containing alpha and the data (Lean: L containing an unspecified finite set s of constants). |
| Lemma 6.2 | density | in part | wording only |
| Theorem 6.3 | noface | not formalized | none needed; optional short lemma on intervals in [0,1]. |
| Theorem 6.3 | rays | not formalized | Short lemma: for a Family whose operatorSupport is contained in finitely many rays {d_j r_j^k}, LimitCover holds with b_j = direction of r_j and mass b_j = 1; then pairconesComplex gives Specializes. Combine I4Contacto.Effective.direction, LimitCover, pairconesComplex. |
| Remark 6.4 | whole | not formalized | Moderate lemma: from a partition with N_j ∈ (D/D_B) derive LimitCover (operatorSupport a) b; would combine Effective.direction, LimitCover and a convexity argument on monomials of power series inverses. |
| Lemma 7.1 | whole | in part | unchanged |
| Lemma 7.2 | whole | in part | unchanged |
| Lemma 7.3 | whole | in part | Formal statement for coprime integers p,q>1 (stable declarations take distinct primes). |
| Lemma 7.4 | whole | in part | none (closed by StableI.Face; the reader's Pivot103 route was not needed). Prove the bridge to the printed statement in Lean. |
| Remark 8.7 | whole | in part | unchanged |
| Remark 8.8 | twists | not formalized | The explicit choice in (i)=>(iii) by twists with characters of Lambda_W / Lambda' is not formalized; (i)=>(iii) itself is CandidateI.TwoForms.operator_of_dim by another construction (CandidateI.Algebraic). |
| Proposition 9.3 | whole | in part | Parts (a), (b) (i) => (iii) and (c) are not formalized; (b) (ii) => (i) only under finitely many components; see the part rows. |
| Proposition 9.3 | (a), (b) (i)=>(iii), (c) | not formalized | First missing lemma: for Q B = N, Q(0) = 1, D = Q/_{X_p=0}, F_k = [X_p^k] B, D^{k+1} F_k is a polynomial of degree <= C_0 (k+1). Then the splitting into pieces with disjoint neighbourhoods, lowest-terms denominators V / D^{n_k} in K[Y], distinct pieces carry distinct irreducible factors (gives (a)), and the minimum-weight argument V in K[Y^{v_i}] (gives (i)=>(iii) and (c)). |
| Proposition 9.3 | (b) (i)<=>(ii) | in part | Part (a) of Proposition 9.3 (finitely many components), then (ii) => (i) without the hypothesis. |
| Proposition 9.3 | example | in part | The explicit series over S = {2, 3, 5}, their coefficients, the reduced denominator, and the density argument for the edge trace of 1/((1-Y)(1-Z)). |
| Remark 9.4 | whole | in part | (1): the comparison of bounds ((b) gives O(h) at the cost of Lemma ev; h exp(C_2 (log log h)^a) = O(h^{1+eps})) is not formalized. (2): from the hypothesis of Corollary twodirections the trace has at most one point at every prime occurring in a common denominator Q (trace_point_of_dim), and under the hypothesis of Theorem A(1) at one prime for every choice of symbols (exists_trace_point_of_A1_any). Not stated: Lambda contained in the segment from x(b) to x(b'); the point named as x(b') (the formal statement says at most one point; internally it is x(v) with v the primitive exponent of the ray); the emptiness when the prime divides b' or there is a single base, which is only in trace_two_bases and trace_one_base under the assumed form s = w b^r b'^k; that decomposition itself (the proof of twodirections). The remark that twodirections gives its bound without Lemma ev is not checked. (4), (5), (6): the three examples are not formalized. |
| Lemma 9.7 | (b) route | under a named hypothesis | changed |
| Lemma 9.7 | all | under a named hypothesis | Lemma ev itself is not formalized in the candidate; the trust module derives it from EvertseInterface |
| Lemma 9.9 | all | in part | no single theorem states the printed lemma for arbitrary theta at real H: CandidateI.Thin.packets takes theta with the conclusion of 9.8 (near, good) at natural H with explicit smallness hypotheses, CandidateI.Thin.small_eventually gives these for large real H, and the floor step is done only inside phases_packets, which (with phases_packets_fam) states the composition of Lemmas 9.8 and 9.9 under (NR); a short corollary of packets and small_eventually would close the row |
| Lemma 9.9 | density | in part | changed |
| Lemma 9.9 | moments | in part | CandidateI.Thin.fourth gives E/Z/^4 <= 2N^2, not the printed equality 2N^2 - N; the bound suffices for the printed consequence (9/16)N^2/(2N^2) = 9/32 |
| Lemma 9.10 | (iii) order bound | under a named hypothesis | TupleInput is proved for an adapted list (tupleInput_adapted) and the prefixes from PrefixShape (pre_gT), inside rankShape_of_adapted. |
| Lemma 9.10 | i | in part | the hypotheses are properties of the printed V_l and F_i^mu that the text states; they are verified for the printed tails only inside thinrank_printed, not in a theorem stating (i) |
| Lemma 9.10 | ii | in part | the twist data are hypotheses; they are verified for the printed tails only inside thinrank_printed |
| Lemma 9.10 | iii | in part | dim_X0 gives dim X_0 = card Mon0 and thincomp_iii_abstract gives dim O^k X >= dim X card Lambda; the identification of card Mon0 with /E/ binom(t-r+d,d) and of card Lambda with binom((k-1)r+d,d) is done only inside thinrank_printed (card_sym_option); the order bound and the supports are hypotheses |
| Proposition 9.12 | adapted basis of a list | under a named hypothesis | Superseded for the adapted list by rankShape_of_adapted. |
| Proposition 9.12 | adapted list (RankShape) | in part | rankShape proves it with no hypothesis (ShareP by shareP, PrefixShape by prefixShape); the statement is the consumer form RankShape (constants and choices in the order used by transferBound_of_shapes, with the packet clause), not the printed wording of Proposition thinrank; not compared clause by clause in this pass. |
| Proposition 9.12 | at scale H | in part | hord0, hord are discharged in thinrank_order; all inputs for an adapted list in rankShape_of_adapted / rankShape. |
| Proposition 9.12 | first inequality | in part | Lemma thincomp (i)-(iii) for the printed operators T_{i,mu} on W = X_0 + ... + X_k |
| Proposition 9.12 | printed tails | in part | the order bound (Theorem fixedorder) and the packet property are explicit hypotheses, not composed with their theorems; recorded deviations: V_l is the span of z^j (y)^nu times at most l operators (inside the printed V_l, same V_0), and ob has one coordinate per element m <= JH of the packet set (repeated packets; R_d unchanged by an injective repetition, bridge not formalized) |
| Proposition 9.12 | tails of dilation >= B | under a named hypothesis | Discharged for an adapted list in rankShape_of_adapted (expansions: symExp;: ShareP, proved in rankShape). |
| Proposition 9.12 | with Theorem fixedorder | under a named hypothesis | Discharged for an adapted list in rankShape_of_adapted. |
| Lemma 9.13 | all | in part | TransferBound states the printed conclusion (for the choices of the first stages, FamChoice, and sigma: H0 and C2 such that for every H >= H0 at which every family satisfies (NR), every nonconstant R0 in O_E[Y] of degree <= u with H >= K_d l(R0) has /R0(xi)/_v >= exp(-C2 H)), for adapted lists with finite trace, every contracting place and every number field E0 (E0 <= E); transferBound proves it with no hypothesis. Only natural H; this suffices for Theorem thin. |
| Remark 9.15 | whole | in part | Consistent with the formal proof: thin_ac_proved ((a) and (c)) takes no hypothesis and thin_of_ev takes Lemma ev (MinimalSumsHypothesis) for (b) only; (a) is derived from the bound of type (c) for the adapted basis (partA_from_adapted with adapted_c). That the closure of thin_ac_proved avoids the provider is for the layer audit at the freeze. The effectivity claims (thresholds and constants not effective) are not formal statements. |
| Lemma 11.1 | whole | in part | Prove the bridge to the printed statement in Lean. |
| Lemma 11.2 | whole | in part | unchanged |
| Lemma 12.1 | whole | in part | none (optionally check the ι ranking in ActiveRow). Prove the bridge to the printed statement in Lean. |
| Lemma 13.1 | whole | in part | Prove the bridge to the printed statement in Lean. |
| Corollary 13.3 | whole | not formalized | Formalize it from rationalShortMeasure, markedTransport and a norm-product lemma (moderate); not started. |
| Theorem 14.1 | example | in part | The value at 2/3 with the displayed series is the row I:sp:t:example:value. Remaining: the nonzero class of (1 - sum_i X_i)^{-1} for every nonempty S (the functional equation is PascalMultinomial.pascal_solution); the scope sentences (joint lists on iota, the comparison with [Dis, Thm 5.1], polynomial operators absorbed in beta_i) have no formal statement. |
| Lemma 14.3 | whole | in part | StableI.Closed.sparseOrder gives, eventually in H, I4Dispersa.ContactFor S H m b p delta, whose conclusion (some coefficient of index <= floor(exp(upperCut))/2 is nonzero) is stated only for reductions red : R -> k onto a field of characteristic p, p prime > d, with red(det minor) != 0. The printed lemma is unconditional for the truncated section columns. Missing in the cited declarations: the existence of such a prime p in (d, m^o(1)) and reduction with nonzero minor (the rc2 proof chooses l > d with l = m^o(1)); cite the lemma of the Theorem 14.1 chain that supplies it. |
| Corollary 16.2 | whole | in part | unchanged |
| Corollary 16.2 | basis | in part | unchanged |
| Corollary 16.2 | ideal | in part | unchanged |
| Lemma 16.3 | whole | in part | Optional generalization: groups indexed by sets of primes with disjoint supports; short. |
| Proposition 16.5 | independence | not formalized | unchanged |
| Remark 16.6 | whole | not formalized | Not formalized. |
| Lemma 16.7 | 2 | in part | unchanged |
| Corollary 16.8 | 2 | not formalized | unchanged |
| Corollary 16.9 | whole | not formalized | No formal statement (the one-value case is CandidateI.Moved.moved, row I:L:movedpoints:first step). |
| Corollary 16.10 | whole | not formalized | Optional: formalize the cell count; medium to long (Fourier inversion over the M-th roots of unity, cell decomposition, rank count). |
| Corollary 16.10 | examples | not formalized | unchanged |
| Corollary 16.11 | lambert | not formalized | Optional: show the coefficient sequence is a Weight S M b D (M = lcm of p^{j_p}, b = lcm of the orders), then use I6B.article_I_B and the symbol-independence lemma; medium. |
| Corollary 16.11 | z | not formalized | Optional: the symbol-independence lemma plus Port103.sparse; medium. |
| Corollary 16.12 | whole | not formalized | unchanged |
| Proposition 17.2 | 01 | not formalized | unchanged |
| Proposition 17.2 | 02 | not formalized | unchanged |
| Proposition 17.2 | 03 | not formalized | unchanged |
| Corollary 17.3 | whole | in part | Second assertion (rank and ideal at each contracting image when all of them lie over one rational place and are related by continuous local Galois automorphisms and roots of unity): not formalized. |
| Corollary 17.3 | 2 | not formalized | Not formalized. |
| Corollary 17.3 | examples | not formalized | Not instantiated. For 3/2, onePlace_printed with v0 the 3-adic place gives the place, which is the 3-adic one because it is the only contracting place. The assertions on 2/3 and on Corollary 16.3 are not formalized. |

## Article II

Statements and separately numbered parts: **73 of 107** proved, 24 in part, 0 under a named hypothesis, 7 not formalized, 3 not provable statements (conjectures, conventions). Counting also the assertions made in the text and the steps of the longest proof: 100 of 221.

| Statement | Label | Status | Public names in `Results.lean` |
|---|---|---|---|
| Main Theorem | `ext:class` | proved |  |
| Conjecture L | `conjL` | not a provable statement |  |
| Corollary 1.1 | `ex:universal` | proved | `universal_example_euler_derivatives` |
| Corollary 1.2 | `ext:example` | proved | `weighted_example_euler_derivatives` |
| Example 1.3 | `ex:paths` | proved |  |
| Proposition 2.1 | `loc:criterion` | proved | `local_criterion` |
| Lemma 2.2 | `loc:curve` | proved in part | `stable_extensions` |
| Proposition 2.3 | `loc:exact` | proved | `divisor_test` |
| Proposition 2.4 | `loc:nonzero` | proved | `divisor_class_nonzero`, `tests_iff_distinct` |
| Example 2.5 | `loc:pair` | proved |  |
| Proposition 2.6 | `loc:poly` | proved | `independent_polynomials` |
| Example 2.7 | `loc:nonperiod` | proved |  |
| Lemma 2.8 | `loc:finite` | proved | `cycle_tests` |
| Proposition 2.9 | `loc:H` | proved | `cycles_and_poles` |
| Corollary 2.10 | `loc:Hcor` | proved | `specialization_under_cycle_tests` |
| Example 2.11 | `loc:example` | proved |  |
| Lemma 3.1 | `norm:place` | proved | `parameter_polynomials` |
| Lemma 3.2 | `norm:wittlaws` | proved | `witt_addition_integral` |
| Lemma 3.3 | `norm:size` | proved in part |  |
| Lemma 3.4 | `norm:diag` | proved in part |  |
| Proposition 3.5 | `norm:fiber` | proved in part |  |
| Lemma 3.6 | `norm:rigid` | proved in part |  |
| Lemma 3.7 | `norm:index` | proved in part |  |
| Lemma 3.8 | `norm:wittsub` | proved | `witt_subgroups` |
| Lemma 3.9 | `norm:scalargen` | proved in part |  |
| Lemma 3.10 | `norm:density` | proved in part |  |
| Lemma 3.11 | `norm:translate` | proved in part |  |
| Corollary 3.12 | `norm:return` | proved in part |  |
| Proposition 4.1 | `core:criterion` | proved in part |  |
| Lemma 4.2 | `arith:box` | proved | `short_multiple` |
| Lemma 4.3 | `core:height` | proved in part | `heights_under_transport` |
| Lemma 4.4 | `main:affine` | proved | `affine_elimination` |
| Remark 4.5 | `core:places` | proved |  |
| Corollary 5.1 | `ext:lift` | proved |  |
| Corollary 5.2 | `core:hyper` | proved |  |
| Proposition 5.3 | `core:labels` | proved in part | `composite_labels_values` |
| Example 5.4 | `core:failed-separation` | proved in part |  |
| Corollary 5.5 | `core:orbit` | proved in part | `orbits_of_one_base` |
| Theorem 5.6 | `mixed:weights` | proved | `constant_family_values` |
| Remark 5.7 | `mixed:scope` | proved in part |  |
| Lemma 5.8 | `mixed:diff` | proved | `divided_differences` |
| Lemma 5.9 | `mixed:reduction` | proved in part |  |
| Lemma 5.10 | `mixed:diffgen` | proved | `constant_system_generic` |
| Lemma 5.11 | `mixed:gluing` | proved in part |  |
| Lemma 5.12 | `mixed:transport` | proved | `transport`, `transport_at_finite_place` |
| Corollary 5.13 | `ext:longer-test` | not formalized |  |
| Example 5.14 | `ext:third-test` | not formalized |  |
| Theorem 6.1 | `profiles:depth` | proved | `uniform_depth` |
| Theorem 6.2 | `profiles:direct` | proved | `algebraic_value_criterion` |
| Corollary 6.3 | `profiles:loss` | proved in part | `total_loss` |
| Corollary 6.4 | `profiles:test` | proved in part | `zero_test_necessary`, `zero_test_sufficient` |
| Proposition 6.5 | `profiles:centres` | not formalized |  |
| Theorem A.1 | `mult:estimate` | proved in part |  |
| Lemma A.2 | `mult:compare` | proved | `power_map_comparison` |
| Lemma A.3 | `mult:projection` | proved | `finite_projection` |
| Lemma A.4 | `mult:cut` | proved | `cutting` |
| Lemma A.5 | `mult:hilbert` | proved | `hilbert_upper`, `hilbert_lower` |
| Lemma A.6 | `mult:separation` | proved | `separation` |

### Article II: what is missing

| Statement | Part | Status | What is missing |
|---|---|---|---|
| Lemma 2.2 | c | in part | Optional: state lemma22 for sigma^h. |
| Lemma 3.3 | whole | in part | II179.lemma33 is stated for abstract rows II159.Row with the hypothesis fits B; that the actual rows of (norm:map) fit B is supplied in the chain by II159, not by a theorem stating Lemma 3.3 |
| Lemma 3.4 | a | in part | Instantiate II245.System with the concrete map, or cite the chain lemmas instead. |
| Lemma 3.4 | b | in part | As for 3.4(a). |
| Lemma 3.4 | c | in part | none, or instantiate II245.maps |
| Lemma 3.4 | d | in part | changed |
| Proposition 3.5 | whole | in part | II241.generic takes II150.Local21 t w, which requires the D-weight to be nonzero at every valid site (weightAt w m (t.D i) != 0); the printed lemma allows d_0 = 0 on chains of length one (it asks a, b != 0 and d_0 != 0 only on chains of length > 1). Missing: the case d_0 = 0 on chains of length one. (Local21 restricts (K3) to small f, a weaker hypothesis.) |
| Lemma 3.6 | whole | in part | the fraction form of the printed statement is not stated as an equivalence with the polynomial form Commutes of II171.lemma36 |
| Lemma 3.7 | whole | in part | MahlerII.Norm.bounded_index_dense is stated for a group with an irreducible topology and continuous left translations (multiplicative notation). Missing in Lean: the instance for the Omega-points of an irreducible algebraic group with the Zariski topology (irreducible space, continuous translations), in additive notation. |
| Lemma 3.9 | whole | in part | Variant of Local21 with d != 0 only where d_w > 1, or a remark in the paper that the formal version assumes d_0 != 0 at all sites. |
| Lemma 3.10 | whole | in part | Weaken Site.sep to M a power of l (the proof uses only M = l^v), or describe 3.10 as formalized under the full (K1). |
| Lemma 3.11 | whole | in part | II189.lemma311 is an abstract statement about a ring A, an endomorphism tau and a family T of translations; the triangular form of tau, the commutation with T and the injectivity on S are hypotheses, and the lemma is not instantiated with the concrete X, G_0, K_r of the printed statement |
| Corollary 3.12 | a | in part | Add a corollary cor312K taking Local21 and cop only: combine II169.cor169 with II209.reverseTests (to supply tests) and A192.estimate; then document the d_0 and (K3) differences. |
| Corollary 3.12 | d | not formalized | unchanged |
| Proposition 4.1 | main | in part | Weaken the summability hypothesis to pointwise summability at sigma(alpha)^(q^k) and derive it from Bounds plus 1/C analytic near 0. |
| Lemma 4.3 | jets | in part | the jets clause holds only for the tower of the Main Theorem (II108.formatTower includes the jet rows); no declaration states it for fixed orders of derivatives in general |
| Proposition 5.3 | all-powers | in part | Prove rankAllPowers: for a finite list n_r>0, choose a_j = part q of the q-free parts, check cases53 via II262.sep (Q=q when g_*=1) or q not dividing a_j, apply II263.rank. |
| Example 5.4 | K1 | in part | State that the divisor classes of the dilates at labels 1 and 2 are proportional (the (K1) failure) using the identity. |
| Corollary 5.5 | no-mahler | not formalized | One-line corollary of II271.orbit. |
| Remark 5.7 | constant-local | in part | Identify the constant list W_i = (1 - V_q S_i)^(-1) Theta_{0,1} (coefficients in Z_(l)) with the Article I series of II221.strictFromWords (seed basisSeed, coefficients in K); II221.strictFromWords belongs to the Article I development and is not checked in this map. |
| Remark 5.7 | constant-face | in part | Lean states the limit-direction input of the strict cover criterion, not condition (ii) of Theorem face; no bridge. |
| Remark 5.7 | constant-words | in part | Word bound after multiplication by finitely many initial labels (new in rc1). |
| Lemma 5.9 | joint system | in part | the dependence hypothesis of relation_of_dependence concerns the coordinates of one triangular system (level zero); the printed hypothesis is a dependence among all scalar coordinates of the joint tuple; graded_generic replaces that step in 5.10 and 5.11 but the printed Lemma 5.9 for the joint system is not stated |
| Lemma 5.11 | whole | in part | the printed hypothesis allows d_0 = 0 on chains of length one ((K1)-(K3) for the variable blocks with d_0 nonzero only on chains of length greater than one); a version of joint_actual_generic without d != 0 on chains of length one, or a proof that Local21 is the printed hypothesis |
| Corollary 5.13 | whole | not formalized | No formal statement: the formal Main Theorem (II204.main204, II204.finite204) takes II106.tests, which contains (R2)(a); the chain test (ext:chain-test) and the replacement of (R2)(a) by it are not formalized. |
| Example 5.14 | whole | not formalized | The example (A = B = 1+X+X^3 over F_2, q = 3: the pair is solvable, the third equation obstructs) has no formal counterpart. |
| Corollary 6.3 | degree | in part | Export: forall N, partial sum N <= natDegree (A d) for every vertex d (hence BddAbove and L = the series). |
| Corollary 6.4 | finite | in part | State N explicitly: least N with /beta/^{l^N} < min /roots of B/. |
| Proposition 6.5 | whole | not formalized | No formal statement of Proposition 6.5 (the computable finite set E of exceptional points; the same set for all labelled argument derivatives). Ingredients: Theorem profiles:depth (row II:profiles:depth, STRONGER, II228.theorem61) and the finite comparison of root sets of Section profiles:transsec. |
| Theorem A.1 | b | not formalized | unchanged |
| Theorem A.1 | d | not formalized | unchanged |

