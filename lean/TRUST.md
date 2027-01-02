# What the results rest on

Every public theorem uses at most the three standard axioms of Mathlib: `propext`, `Classical.choice`, `Quot.sound`. No proof contains `sorry`.

The list of axioms does not show three other things, which this file separates:

* **hypotheses**: whether the statement of a theorem has a published result as an argument;
* **dependence of the proof**: which libraries by other authors a proof uses. `#print axioms` does not tell, because a theorem proved with such a library has the same three axioms. The audits of
  `verification/` read it from the graph of constants of the compiled project;
* **imports**: a file can import a library that its theorems do not use.

Whether a formal statement says what the article prints is a fourth question, and Lean does not decide it. See `COVERAGE.md` and the lines "Difference:" in `Main.lean`.

| Part of the project | Hypotheses | Libraries used by the proofs, and imported |
|---|---|---|
| Article I: `MahlerEquations/ArticleI.lean` and what it imports | the published inputs (a) and (b), in the theorems that need them | Mathlib |
| `MahlerEquations/ArticleI/Supplement.lean` | none | Mathlib, `third_party/subspace` for (a), `third_party/matveev` for (b) |
| Article II: `MahlerEquations/ArticleII.lean` and what it imports | none that stands for a published theorem | Mathlib, `third_party/openai` |

## The two published inputs of Article I

Both are stated in `MahlerEquations/ArticleI/ExternalInputs.lean`.

**Input (a).** J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984), Corollary 1. Lean: `EvertseCorollary`, as an argument `[ExternalInput.Evertse]`. For
`n ≥ 1`, a finite set `S` of primes and `0 < ε < 1`, there are only finitely many tuples `(z_0, …, z_n)` of nonzero integers with greatest common divisor 1, sum 0 and no vanishing proper subsum,
such that

    ∏_i (|z_i| ∏_{p ∈ S} |z_i|_p) ≤ (max_i |z_i|)^(1-ε).

In the original the bound is `c · (max_i |z_i|)^d` with `c > 0` and `0 ≤ d < 1`; the article uses the case `c = 1`, `d = 1 - ε`. The theorem gives no bound for the tuples. It is ineffective, and so is
everything derived from it here.

**Input (b).** A lower bound for linear forms in logarithms. Lean: `LogarithmBound`, as an argument `[ExternalInput.Logarithms]`. For distinct primes `p_1, …, p_k` there is a constant `C` such that
`|∑ b_i log p_i| ≥ B^(-C)` whenever the sum is not zero, the `b_i` are integers, `|b_i| ≤ B` and `B ≥ 2`. The article takes it from E. M. Matveev, Izv. Math. 64 (2000), Corollary 2.3, which gives
an explicit `C`. The value of `C` is not used.

Comparison with the published texts:

* Evertse's Corollary 1 was read in the original (conditions (9) to (12), p. 227) and compared with `EvertseCorollary`, by an AI system.
* The statement of Corollary 2.3 in the English original of Matveev's paper (pp. 1218–1219, including (1.3), (1.4) and (2.4)) was checked against input (b) with AI assistance. This comparison concerns
  the statement and its specialization to rational primes. It does not certify the proof of Matveev's theorem.

## The theorems of Article I that use an input

63 of the 255 public theorems of `Main.lean` and `Results.lean`. All others use neither input. `INDEX.md` has the input of every name.

| Statement | Lean name | Input |
|---|---|---|
| Theorem A | `rank_preservation` | (a) and (b); case (1) neither |
| Theorem A | `rank_preservation_case_two` | (a) |
| Theorem A | `rank_preservation_case_three` | (b) |
| Theorem A | `rank_preservation_pisot_salem` | (a) |
| Theorem A | `rank_preservation_polynomial` | (b) |
| Theorem A | `rank_preservation_polynomial_at_place` | (b) |
| Theorem A | `pisot_salem_integer_reciprocal` | (a) |
| Theorem A | `pisot_salem_sqrt_two` | (a) |
| Corollary 1.3 | `infinite_prime_sets` | (a) and (b) |
| Theorem 2.1 | `symbols_values_of_pisot_salem` | (a) |
| Theorem 2.1 | `symbols_values_at_common_place` | (a) |
| Corollary 2.3 | `scalar_values_pisot_salem` | (a) |
| Corollary 2.3 | `scalar_values_polynomial` | (b) |
| Corollary 2.5 | `lifting_without_degree_increase` | (a) and (b) |
| Corollary 2.6 | `homogeneous_lifting` | (a) and (b) |
| Corollary 2.7 | `euler_derivatives_rank_and_ideal` | (a) |
| Corollary 2.7 | `ordinary_derivatives_rank` | (a) |
| Corollary 2.7 | `euler_derivatives_polynomial` | (b) |
| Corollary 2.7 | `ordinary_derivatives_polynomial` | (b) |
| Lemma 3.3 | `minimal_sums` | (a) |
| Theorem 6.3 | `symbols_values_of_strict_cover` | (a) |
| Remark 6.4 | `partition_of_denominator_values` | (a) |
| Theorem 8.1 | `lower_bound_of_strict_cover` | (a) |
| Theorem 9.2 | `finite_trace_three_assertions` | (a) |
| Theorem 9.2 | `finite_trace_theorem` | (a) |
| Corollary 9.5 | `several_bases_linear_bound` | (a) |
| Lemma 9.7 | `short_relations` | (a) |
| Lemma 9.7, Lemma 9.8, Lemma 9.9 | `packets_of_families` | (a) |
| Theorem 10.1 | `band_independence_at_place` | (a) |
| Theorem 10.1 | `band_independence` | (a) |
| Theorem 10.1 | `band_independence_algebraic` | (a) |
| Theorem 10.1 | `band_measure` | (a) |
| Theorem 10.1 | `band_measure_displayed` | (a) |
| Lemma 11.2 | `coefficient_window` | (a) |
| Lemma 12.1 | `leading_term_detected` | (a) |
| Lemma 13.1 | `one_descent_step` | (a) |
| Corollary 13.3 | `lower_bound_of_pisot_salem` | (a) |
| Theorem 13.4 | `single_series` | (a) |
| Theorem 13.4 | `single_series_pisot_salem` | (a) |
| Theorem 13.4 | `lambert_sum_transcendental` | (a) |
| Theorem 14.1 | `polynomial_seed_values` | (b) |
| Theorem 14.1 | `polynomial_seed_lower_bound` | (b) |
| Theorem 14.1 | `polynomial_seed_measure` | (b) |
| Lemma 14.3 | `sparse_contact_printed` | (b) |
| Corollary 14.4 | `polynomial_seed_values_at_place` | (b) |
| Corollary 14.4 | `polynomial_seed_lower_bound_at_place` | (b) |
| Proposition 16.1 | `convex_regions_polynomial` | (b) |
| Proposition 16.1 | `convex_regions_pisot_salem` | (a) |
| Corollary 16.2 | `first_powers_polynomial_seed` | (b) |
| Corollary 16.2 | `first_powers_pisot_salem` | (a) |
| Corollary 16.2 | `first_powers_polynomial` | (b) |
| Corollary 16.2 | `first_powers_derivatives_pisot_salem` | (a) |
| Corollary 16.4 | `rectangle_values_polynomial` | (b) |
| Corollary 16.4 | `rectangle_derivatives_pisot_salem` | (a) |
| Corollary 16.4 | `rectangle_ordinary_derivatives_pisot_salem` | (a) |
| Corollary 16.11 | `parameter_derivatives` | (b) |
| Corollary 17.3 | `common_place_of_contracting_place` | (a) |
| Corollary 17.3 | `common_place_any_field` | (a) |
| Corollary 17.3 | `transfer_along_orbit` | (a) |
| The series displayed after Theorem 14.1 | `three_prime_series_transcendental` | (b) |
| p. 6 | `ordered_factorizations` | (b) |
| p. 79 | `linear_rank_at_rational_points` | (a) |
| p. 108 | `conjectureC_of_extension_of_evertse` | (a) |

`rank_preservation` has the three cases of Theorem A in one statement, so as a whole it has both arguments. Case (1) alone is `rank_preservation_case_one` and uses neither; case (2) is
`rank_preservation_case_two`, with (a); case (3) is `rank_preservation_case_three`, with (b).

Two theorems use no input because their hypothesis is a result of the article that does: `finite_trace_linear_bound`, Theorem 9.2 (b), is stated from Lemma 3.3, and
`trace_theorem_from_short_relations` proves Theorem 9.2 from Lemma 9.7. The versions from input (a) are `finite_trace_three_assertions`, with the three assertions of Theorem 9.2, and
`finite_trace_linear_bound_of_evertse`.

`PublishedInputs.lean` gives the principal theorems of the table with the published statement as an ordinary hypothesis. Their names end in `_of_evertse`, `_of_logarithms` or `_of_inputs`.

## The supplement

`Supplement.lean` proves `EvertseCorollary` and `LogarithmBound` and declares both as instances, so that the arguments disappear. What its theorems use, from `verification/Supplement.txt`:

| Lean name, in `MahlerEquations.ArticleI.Supplement` | Library |
|---|---|
| `band_independence_at_place` | subspace |
| `common_place_of_contracting_place` | subspace |
| `evertse` | subspace |
| `evertseCorollary` | subspace |
| `finite_trace_linear_bound` | subspace |
| `finite_trace_theorem` | subspace |
| `finite_trace_three_assertions` | subspace |
| `infinite_prime_sets` | subspace, Matveev |
| `logarithmBound` | Matveev |
| `logarithms` | Matveev |
| `lower_bound_of_strict_cover` | subspace |
| `polynomial_seed_lower_bound` | Matveev |
| `polynomial_seed_lower_bound_at_place` | Matveev |
| `polynomial_seed_values` | Matveev |
| `polynomial_seed_values_at_place` | Matveev |
| `rank_preservation` | subspace, Matveev |
| `rank_preservation_case_three` | Matveev |
| `rank_preservation_case_two` | subspace |
| `rationalSubspace` | subspace |
| `symbols_values_at_common_place` | subspace |
| `symbols_values_of_pisot_salem` | subspace |
| `symbols_values_of_strict_cover` | subspace |
| `three_prime_series_transcendental` | Matveev |

**The subspace theorem** (`third_party/subspace`). The imported statement is an effective subspace theorem over every number field: beyond an explicit height, every solution lies in a hyperplane of
explicitly bounded height. Only its case of rational forms and integral points is used here. The imported statement is much stronger than input (a). `verification/WeakAbc.lean` derives from it an inequality of `abc`
type with a fixed exponent:

    log max(a, b) ≤ max(144, B (1 + log rad(ab(a + b))))   for coprime a, b ≥ 1, with an explicit constant B.

We do not know a published proof of an inequality of that kind, although we have not made a systematic search. Such a result would be new and strong. **We have not reviewed the imported proof as
mathematics.** It has 2,700 modules, and we do not know of its publication in a journal. Lean checks it like any other proof, and the same three axioms appear. Until specialists confirm it, we recommend citing
the theorems with input (a) as a hypothesis. No theorem of the article needs the stronger form.

**Matveev's bound** (`third_party/matveev`). The imported theorem is `Matveev.matveev_real`, the real case, with explicit constants, in the form of Y. Bugeaud, M. Mignotte and S. Siksek, Ann. of Math. 163 (2006), Theorem 9.4.
The theorem was compared with the arXiv version `math/0403046`, by an AI system. It gives input (b). The explicit constant is not used.

## Article II

No theorem has a published result as a hypothesis, and no module of Article II imports a module of Article I.

73 of the 121 public theorems rest on Mathlib and this project alone. The others also use the OpenAI library, which enters as compiled proofs: facts on Hilbert functions, Krull dimension and
Gröbner bases, through Theorem A.1 (`multiplicity_estimate`), and in Section 5 also the library's name for the coefficient of a polynomial and simple lemmas on it. The principal theorems
(`Main.lean`) that do not use it: `solves_iff`, `residual_hypotheses_iff`, `pivot_iff`, `vertex_iff`, `value_iff`, `value_at_place_iff`, `divisor_class_nonvanishing`, `regular_value_iff`, `constant_weight_equation`, `holomorphic_solution_iff`, `holomorphic_solution_iff_at_fixed_parameters`.

## How to check this file

`scripts/verify.sh` computes the axioms, the inputs and the libraries of every public theorem again and compares them with the lists in `verification/`.
