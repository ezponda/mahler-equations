# Article I · Rank and Algebraic Relations among Values

[Read the paper](../Mahler-I-R9.pdf) · [TeX source](main.tex) · [Verification status](../../VERIFICATION.md) · [Full Lean index](../../lean/INDEX.md)

[Theorem 2.1(c)](operators.tex#L68) gives one contracting place for all lists. For a prescribed place, compare the criteria in [Theorem A](opening.tex#L102) with [Theorem 9.2](thin.tex#L105) on finite trace. Theorem B treats polynomials in the prime valuations. For the first N powers, see [Corollary 16.2](grids.tex#L67).

## From the paper to Lean

These 29 entries follow the principal statements in `Main.lean`. The paper link opens the relevant TeX passage. The next two links lead to the formal statement and its proof in the development. Several entries can describe one printed result.

The input column follows the source annotations. Input (a) is Evertse and input (b) is the logarithmic lower bound from Matveev. “None” refers to these two inputs. [PublishedInputs.lean](../../lean/MahlerEquations/ArticleI/PublishedInputs.lean) isolates the hypotheses and supplies the alternative statements for Theorem 9.2(b). The selection of infinite prime sets in Corollary 1.3 is not part of this formalization.

| Paper | Lean statement | Proof | Input |
|---|---|---|---|
| [Abstract, first paragraph](main.tex#L73) | [`opening_series_relations`](../../lean/MahlerEquations/ArticleI/Main.lean#L193) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L213) | none |
| [Section 1.3](opening.tex#L634) | [`smooth_exponent_series_transcendental`](../../lean/MahlerEquations/ArticleI/Main.lean#L211) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L232) | none |
| [Section 1, "Functional rank"](opening.tex#L33) | [`functional_rank_eq_class_rank`](../../lean/MahlerEquations/ArticleI/Main.lean#L221) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L243) | none |
| [Theorem A](opening.tex#L102) | [`rank_preservation`](../../lean/MahlerEquations/ArticleI/Main.lean#L244) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L266) | (1) none, (2) input (a), (3) input (b) |
| [Theorem B](opening.tex#L409) | [`valuation_weights_rank_and_ideal`](../../lean/MahlerEquations/ArticleI/Main.lean#L293) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L335) | none |
| [Corollary 1.1](opening.tex#L435) | [`valuation_polynomials_rank`](../../lean/MahlerEquations/ArticleI/Main.lean#L311) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L363) | none |
| [Corollary 1.1](opening.tex#L435) | [`valuation_monomials_algebraicIndependent`](../../lean/MahlerEquations/ArticleI/Main.lean#L323) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L375) | none |
| [Corollary 1.2](opening.tex#L455) | [`smooth_lambert_sums_algebraicIndependent`](../../lean/MahlerEquations/ArticleI/Main.lean#L332) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L384) | none |
| [Corollary 1.2](opening.tex#L455) | [`smooth_lambert_sums_one_half`](../../lean/MahlerEquations/ArticleI/Main.lean#L340) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L392) | none |
| [From `𝓕` to symbols](operators.tex#L39) | [`exists_symbols`](../../lean/MahlerEquations/ArticleI/Main.lean#L359) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L411) | none |
| [Theorem 2.1 (a)](operators.tex#L68) | [`symbols_functional_rank`](../../lean/MahlerEquations/ArticleI/Main.lean#L376) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L432) | none |
| [Theorem 2.1 (b)](operators.tex#L68) | [`symbols_values_of_pisot_salem`](../../lean/MahlerEquations/ArticleI/Main.lean#L394) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L450) | input (a) |
| [Theorem 2.1 (c)](operators.tex#L68) | [`symbols_values_at_common_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L413) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L470) | input (a) |
| [Theorem 2.8](operators.tex#L340) | [`symbols_values_of_two_prime_faces`](../../lean/MahlerEquations/ArticleI/Main.lean#L438) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L503) | none |
| [Theorem 5.1](orders.tex#L16) | [`zero_estimate_of_fixed_list`](../../lean/MahlerEquations/ArticleI/Main.lean#L464) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L530) | none |
| [Theorem 6.3](transfer.tex#L227) | [`symbols_values_of_strict_cover`](../../lean/MahlerEquations/ArticleI/Main.lean#L485) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L563) | input (a) |
| [Theorem 8.1, under the support condition of Theorem 6.3](local.tex#L20) | [`lower_bound_of_strict_cover`](../../lean/MahlerEquations/ArticleI/Main.lean#L513) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L603) | input (a) |
| [Theorem 8.1, under the support condition of Theorem 2.8](local.tex#L20) | [`lower_bound_of_two_prime_faces`](../../lean/MahlerEquations/ArticleI/Main.lean#L540) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L636) | none |
| [One common prime](local.tex#L158) | [`lower_bound_of_common_prime`](../../lean/MahlerEquations/ArticleI/Main.lean#L570) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L670) | none |
| [Theorem 9.2 as stated in the introduction](opening.tex#L243) | [`rank_preservation_of_finite_trace`](../../lean/MahlerEquations/ArticleI/Main.lean#L611) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L714) | none |
| [Theorem 9.2 (a), (c)](thin.tex#L105) | [`finite_trace_values_and_bound`](../../lean/MahlerEquations/ArticleI/Main.lean#L638) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L750) | none |
| [Theorem 9.2 (b)](thin.tex#L105) | [`finite_trace_linear_bound`](../../lean/MahlerEquations/ArticleI/Main.lean#L663) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L778) | input (a), only through the hypothesis `lemma_ev` |
| [Theorem 14.1](sparse.tex#L25) | [`polynomial_seed_values`](../../lean/MahlerEquations/ArticleI/Main.lean#L695) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L812) | input (b) |
| [Theorem 14.1](sparse.tex#L25) | [`polynomial_seed_lower_bound`](../../lean/MahlerEquations/ArticleI/Main.lean#L717) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L834) | input (b) |
| [The series displayed after Theorem 14.1](sparse.tex#L47) | [`three_prime_series_transcendental`](../../lean/MahlerEquations/ArticleI/Main.lean#L738) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L858) | input (b) |
| [Corollary 14.4](sparse.tex#L507) | [`polynomial_seed_values_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L753) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L873) | input (b) |
| [Corollary 14.4](sparse.tex#L507) | [`polynomial_seed_lower_bound_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L775) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L895) | input (b) |
| [Corollary 15.4](values.tex#L176) | [`valuation_weights_at_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L806) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L927) | none |
| [Corollary 17.3](question.tex#L166) | [`common_place_of_contracting_place`](../../lean/MahlerEquations/ArticleI/Main.lean#L828) | [proof](../../lean/development/extensions/CandidateI/Principal.lean#L949) | input (a) |

## Reproduce

From the repository root, build this paper with pdfLaTeX and check its Lean entry point independently.

```sh
(cd papers/I && for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)
cd lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleI
```

See the [build guide](../../lean/BUILD.md) for prerequisites and the combined audit. The [source map check](../../tools/reading_map.py) detects moved anchors and declarations. It cannot certify mathematical equivalence.
