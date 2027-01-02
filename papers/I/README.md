# Article I · Rank and Algebraic Relations among Values

[Read the paper](../Mahler-I.pdf) · [TeX source](main.tex) · [Verification status](../../VERIFICATION.md) · [Full Lean index](../../lean/INDEX.md)

[Theorem 2.1(c)](operators.tex#L68) gives one contracting place for all lists. For a prescribed place, compare the criteria in [Theorem A](opening.tex#L97) with [Theorem 9.2](thin.tex#L107) on finite trace. Theorem B treats polynomials in the prime valuations. For the first N powers, see [Corollary 16.2](grids.tex#L67).

In Lean, [the three cases of Theorem A](../../lean/MahlerEquations/ArticleI/Main.lean#L324) are also stated one by one, each with the published input that it needs, and [Theorem 9.2](../../lean/MahlerEquations/ArticleI/Main.lean#L836) with its three assertions. [Corollary 1.3](../../lean/MahlerEquations/ArticleI/Main.lean#L459) is formalized in this version, which is later than the note at the end of the paper.

## From the paper to Lean

These 36 entries are the statements of `Main.lean`, in the order of that file. The paper link opens the relevant TeX passage. The next two links lead to the formal statement and its proof in the development. Several entries can describe one printed result. The [full index](../../lean/INDEX.md) has every numbered statement.

The input column comes from the audit of the compiled proofs. Input (a) is Evertse and input (b) is the logarithmic lower bound from Matveev. “none” means that the theorem has neither as an argument. [PublishedInputs.lean](../../lean/MahlerEquations/ArticleI/PublishedInputs.lean) gives the same theorems with the published statement as an ordinary hypothesis, and [Supplement.lean](../../lean/MahlerEquations/ArticleI/Supplement.lean) proves both inputs from two libraries by other authors. See [what the results rest on](../../lean/TRUST.md).

| Paper | Lean statement | Proof | Input |
|---|---|---|---|
| [Abstract, first paragraph](main.tex#L73) | [`opening_series_relations`](../../lean/MahlerEquations/ArticleI/Main.lean#L227) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L209) | none |
| [Section 1.3](opening.tex#L607) | [`smooth_exponent_series_transcendental`](../../lean/MahlerEquations/ArticleI/Main.lean#L245) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L228) | none |
| [Section 1, "Functional rank"](opening.tex#L33) | [`functional_rank_eq_class_rank`](../../lean/MahlerEquations/ArticleI/Main.lean#L255) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L239) | none |
| [Theorem A](opening.tex#L97) | [`rank_preservation`](../../lean/MahlerEquations/ArticleI/Main.lean#L278) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L262) | (a) and (b) |
| [Theorem A (1)](opening.tex#L97) | [`rank_preservation_case_one`](../../lean/MahlerEquations/ArticleI/Main.lean#L324) | [proof](../../lean/development/extensions/CandidateI/Direct.lean#L246) | none |
| [Theorem A (2)](opening.tex#L97) | [`rank_preservation_case_two`](../../lean/MahlerEquations/ArticleI/Main.lean#L345) | [proof](../../lean/development/extensions/CandidateI/Direct.lean#L270) | (a) |
| [Theorem A (3)](opening.tex#L97) | [`rank_preservation_case_three`](../../lean/MahlerEquations/ArticleI/Main.lean#L366) | [proof](../../lean/development/extensions/CandidateI/Direct.lean#L294) | (b) |
| [Theorem B](opening.tex#L401) | [`valuation_weights_rank_and_ideal`](../../lean/MahlerEquations/ArticleI/Main.lean#L391) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L331) | none |
| [Corollary 1.1](opening.tex#L427) | [`valuation_polynomials_rank`](../../lean/MahlerEquations/ArticleI/Main.lean#L409) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L359) | none |
| [Corollary 1.1](opening.tex#L427) | [`valuation_monomials_algebraicIndependent`](../../lean/MahlerEquations/ArticleI/Main.lean#L421) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L371) | none |
| [Corollary 1.2](opening.tex#L447) | [`smooth_lambert_sums_algebraicIndependent`](../../lean/MahlerEquations/ArticleI/Main.lean#L430) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L380) | none |
| [Corollary 1.2](opening.tex#L447) | [`smooth_lambert_sums_one_half`](../../lean/MahlerEquations/ArticleI/Main.lean#L438) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L388) | none |
| [Corollary 1.3](opening.tex#L479) | [`infinite_prime_sets`](../../lean/MahlerEquations/ArticleI/Main.lean#L459) | [proof](../../lean/development/extensions/CandidateI/InfinitePrimes.lean#L33) | (a) and (b) |
| [Abstract](main.tex#L101) | [`infinite_lambert_subsums`](../../lean/MahlerEquations/ArticleI/Main.lean#L481) | [proof](../../lean/development/extensions/CandidateI/InfinitePrimes.lean#L101) | none |
| [Lemma 3.1, existence](normal.tex#L16) | [`exists_symbols`](../../lean/MahlerEquations/ArticleI/Main.lean#L503) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L407) | none |
| [Theorem 2.1 (a)](operators.tex#L68) | [`symbols_functional_rank`](../../lean/MahlerEquations/ArticleI/Main.lean#L520) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L428) | none |
| [Theorem 2.1 (b)](operators.tex#L68) | [`symbols_values_of_pisot_salem`](../../lean/MahlerEquations/ArticleI/Main.lean#L538) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L446) | (a) |
| [Theorem 2.1 (c)](operators.tex#L68) | [`symbols_values_at_common_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L557) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L466) | (a) |
| [Theorem 2.8](operators.tex#L340) | [`symbols_values_of_two_prime_faces`](../../lean/MahlerEquations/ArticleI/Main.lean#L582) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L499) | none |
| [Theorem 5.1](orders.tex#L16) | [`zero_estimate_of_fixed_list`](../../lean/MahlerEquations/ArticleI/Main.lean#L608) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L526) | none |
| [Theorem 6.3](transfer.tex#L227) | [`symbols_values_of_strict_cover`](../../lean/MahlerEquations/ArticleI/Main.lean#L629) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L559) | (a) |
| [Theorem 8.1, under the support condition of Theorem 6.3](local.tex#L21) | [`lower_bound_of_strict_cover`](../../lean/MahlerEquations/ArticleI/Main.lean#L657) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L599) | (a) |
| [Theorem 8.1, under the support condition of Theorem 2.8](local.tex#L21) | [`lower_bound_of_two_prime_faces`](../../lean/MahlerEquations/ArticleI/Main.lean#L684) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L632) | none |
| [One common prime](local.tex#L158) | [`lower_bound_of_common_prime`](../../lean/MahlerEquations/ArticleI/Main.lean#L714) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L666) | none |
| [Theorem 9.2 as stated in the introduction](opening.tex#L236) | [`rank_preservation_of_finite_trace`](../../lean/MahlerEquations/ArticleI/Main.lean#L755) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L710) | none |
| [Theorem 9.2 (a), (c)](thin.tex#L107) | [`finite_trace_values_and_bound`](../../lean/MahlerEquations/ArticleI/Main.lean#L782) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L746) | none |
| [Theorem 9.2 (b)](thin.tex#L107) | [`finite_trace_linear_bound`](../../lean/MahlerEquations/ArticleI/Main.lean#L808) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L774) | none |
| [Theorem 9.2](thin.tex#L107) | [`finite_trace_three_assertions`](../../lean/MahlerEquations/ArticleI/Main.lean#L836) | [proof](../../lean/development/extensions/CandidateI/Direct.lean#L318) | (a) |
| [Theorem 10.1](band.tex#L40) | [`band_independence_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L871) | [proof](../../lean/development/extensions/CandidateI/Direct.lean#L356) | (a) |
| [Theorem 14.1](sparse.tex#L25) | [`polynomial_seed_values`](../../lean/MahlerEquations/ArticleI/Main.lean#L891) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L808) | (b) |
| [Theorem 14.1](sparse.tex#L25) | [`polynomial_seed_lower_bound`](../../lean/MahlerEquations/ArticleI/Main.lean#L913) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L830) | (b) |
| [The series displayed after Theorem 14.1](sparse.tex#L47) | [`three_prime_series_transcendental`](../../lean/MahlerEquations/ArticleI/Main.lean#L934) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L854) | (b) |
| [Corollary 14.4](sparse.tex#L515) | [`polynomial_seed_values_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L949) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L869) | (b) |
| [Corollary 14.4](sparse.tex#L515) | [`polynomial_seed_lower_bound_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L971) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L891) | (b) |
| [Corollary 15.4](values.tex#L184) | [`valuation_weights_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L1002) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L923) | none |
| [Corollary 17.3](question.tex#L166) | [`common_place_of_contracting_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L1024) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L945) | (a) |

## Reproduce

From the repository root, build this paper with pdfLaTeX and check its Lean entry point independently.

```sh
(cd papers/I && for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)
cd lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleI
```

See the [build guide](../../lean/BUILD.md) for prerequisites and the audits. The [source map check](../../tools/reading_map.py) detects moved anchors and declarations. It cannot certify mathematical equivalence.
