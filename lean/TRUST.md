# What the results rest on

The audit checks for axioms other than `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](../VERIFICATION.md) for the status of the combined build. The dependency notes below describe the underlying development.

The output of `#print axioms` does not identify the libraries a proof uses. This file describes those dependencies. For differences between statements and the printed text, consult the “Difference” notes in each article's `Main.lean`. The table in `COVERAGE.md` records an earlier revision.

## In short

* **Article II** uses no published theorem as a hypothesis. Most of its principal theorems use some
  commutative algebra from a library by OpenAI, which is included and compiled with the project.
* **Article I** uses two published theorems, called input (a) and input (b) in its Section 3. The theorems
  that need neither are marked "none" in the first table. They depend only on Mathlib and on the files of this
  project.
* For results using (a) or (b), compare `Main.lean` with `PublishedInputs.lean`. Most versions in `Main.lean` rely on the bundled proofs. Theorem 9.2(b) is an exception. Its statement in `Main.lean` assumes the conclusion of Lemma 3.3. In `PublishedInputs.lean` one version assumes Evertse's corollary and another derives it from the bundled subspace theorem.
* **We have not reviewed the imported proof of the subspace theorem as mathematics.** The bundled subset has 2,716 modules, and
  its statement is much stronger than what the article needs. For the theorems that use (a) we recommend citing
  the version of `PublishedInputs.lean`.

For the role of the OpenAI library in Article II, see the table and the note on polynomial coefficients below.

## The two inputs of Article I

**Input (a).** J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984),
Corollary 1. Lean: `EvertseCorollary`. For `n ≥ 1`, a finite set `S` of primes and `0 < ε < 1`, there are only finitely
many tuples `(z_0, …, z_n)` of nonzero integers with greatest common divisor 1, sum 0 and no vanishing proper
subsum, such that

    ∏_i (|z_i| ∏_{p ∈ S} |z_i|_p) ≤ (max_i |z_i|)^(1-ε).

In the original the bound is `c · (max_i |z_i|)^d` with `c > 0` and `0 ≤ d < 1`; the article uses the case `c = 1`,
`d = 1 - ε`. The theorem gives no bound for the tuples. It is ineffective, and so is everything derived from it here.

**Input (b).** A lower bound for linear forms in logarithms. Lean: `LogarithmBound`. For distinct primes
`p_1, …, p_k` there is a constant `C` such that `|∑ b_i log p_i| ≥ B^(-C)` whenever the sum is not zero, the `b_i` are
integers, `|b_i| ≤ B` and `B ≥ 2`. The article refers to E. M. Matveev, Izv. Math. 64 (2000), Corollary 2.3, which gives an
explicit `C`. The value of `C` is not used.

Both are stated in `MahlerEquations/ArticleI/PublishedInputs.lean`. A reader who accepts these two statements needs
nothing else from outside for Article I.

## Principal theorems of Article I

| Theorem | Lean name | Published input |
|---|---|---|
| Abstract, first paragraph | `opening_series_relations` | none |
| Section 1.3 | `smooth_exponent_series_transcendental` | none |
| Functional rank | `functional_rank_eq_class_rank` | none |
| Theorem A | `rank_preservation` | case (1) none, case (2) (a), case (3) (b) |
| Theorem B | `valuation_weights_rank_and_ideal` | none |
| Corollary 1.1 | `valuation_polynomials_rank`, `valuation_monomials_algebraicIndependent` | none |
| Corollary 1.2 | `smooth_lambert_sums_algebraicIndependent`, `smooth_lambert_sums_one_half` | none |
| Lemma 3.1, for lists | `exists_symbols` | none |
| Theorem 2.1 (a) | `symbols_functional_rank` | none |
| Theorem 2.1 (b), (c) | `symbols_values_of_pisot_salem`, `symbols_values_at_common_place` | (a) |
| Theorem 2.8 | `symbols_values_of_two_prime_faces` | none |
| Theorem 5.1 | `zero_estimate_of_fixed_list` | none |
| Theorem 6.3 | `symbols_values_of_strict_cover` | (a) |
| Theorem 8.1, support condition of Theorem 6.3 | `lower_bound_of_strict_cover` | (a) |
| Theorem 8.1, support condition of Theorem 2.8 | `lower_bound_of_two_prime_faces` | none |
| Section 8, one common prime | `lower_bound_of_common_prime` | none |
| Theorem 9.2 (a), (c) | `finite_trace_values_and_bound`, `rank_preservation_of_finite_trace` | none |
| Theorem 9.2 (b) | `finite_trace_linear_bound` | (a), through Lemma 3.3, which is a hypothesis there |
| Theorem 14.1 | `polynomial_seed_values`, `polynomial_seed_lower_bound` | (b) |
| Series after Theorem 14.1 | `three_prime_series_transcendental` | (b) |
| Corollary 14.4 | `polynomial_seed_values_at_place`, `polynomial_seed_lower_bound_at_place` | (b) |
| Corollary 15.4 | `valuation_weights_at_place` | none |
| Corollary 17.3, first assertion | `common_place_of_contracting_place` | (a) |

To obtain the version with the input as a hypothesis, add `_of_inputs` (Theorem A), `_of_evertse` for (a) or
`_of_logarithms` for (b) to the name. Theorem 9.2 (b) also has `finite_trace_linear_bound_unconditional`, which uses the imported
subspace theorem.

`rank_preservation` puts the three cases of Theorem A in one statement, so as a whole it uses both inputs. The
Lean proof of case (1) uses neither.

## Principal theorems of Article II

| Uses | Theorems |
|---|---|
| Mathlib and this project only | `divisor_class_nonvanishing` (Proposition 2.4) and the theorems that unfold a definition: `solves_iff`, `residual_hypotheses_iff`, `pivot_iff`, `vertex_iff`, `value_iff`, `value_at_place_iff`, `regular_value_iff`, `constant_weight_equation` |
| also the OpenAI library | all other theorems of `MahlerEquations/ArticleII/Main.lean`, through Theorem A.1 (`multiplicity_estimate`) |

The part of the OpenAI library that is used proves facts on Hilbert functions, Krull dimension and Gröbner bases. Six
theorems (`functions_algebraicIndependent`, `hypertranscendental`, `mixed_weights`, `mixed_weights_at_finite_place`,
`mixed_example_algebraicIndependent`, `mixed_example_ranks`) also use its name for the coefficient of a polynomial (an abbreviation of
Mathlib's) and simple lemmas on it.
It enters as compiled proofs, not as hypotheses. No module of Article II imports a module of Article I.

## What the imported theorems say

**Subspace theorem.** The imported statement is `EffectiveSubspace.Statement`, in
`third_party/subspace/Statements/EffectiveSubspace.lean`.

* It is a subspace theorem over every number field, not a statement on sums of integers. Input (a) follows from
  its case over `ℚ`.
* It is effective. Beyond an explicit height, every solution lies in a hyperplane of explicitly bounded height.

The paper needs only the qualitative consequence above. The version with Evertse's corollary as an explicit hypothesis lets the reader assess this step independently of the stronger imported result.

**Matveev's bound.** The imported theorem is `Matveev.matveev_real`, the real case, with explicit constants, of
Y. Bugeaud, M. Mignotte and S. Siksek, Ann. of Math. 163 (2006), Theorem 9.4. It gives input (b). The explicit
constant is not used.

## What has been compared with the published texts

* Evertse's Corollary 1 was read in the original (conditions (9) to (12), p. 227) and compared with `EvertseCorollary`.
* Theorem 9.4 of Bugeaud, Mignotte and Siksek was read in the arXiv version, `math/0403046`.
* Input (b) was checked against [Matveev](https://www.mathnet.ru/eng/im314), pp. 1218–1219, including Corollary 2.3. The supplementary proof instead uses a multiplicative bound on the distance of a product from 1. This comparison concerns the application in the paper. It does not certify the imported proof.

These AI-assisted comparisons have not been independently certified.

## How to check this file

The dependency notes reflect an earlier analysis of the graph of constants. Check them again for this tree.
`scripts/verify.sh` recomputes which public theorems reach the third-party proofs. See `BUILD.md`.
