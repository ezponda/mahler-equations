# Article II · Algebraic Independence via Witt Vectors

[Read the paper](../Mahler-II-R11.pdf) · [TeX source](main.tex) · [Verification status](../../VERIFICATION.md) · [Full Lean index](../../lean/INDEX.md)

Start with the test on zeros in [Theorem Z](opening.tex#L56). Compare its [proof in Section 6.3](profiles.tex#L269) with the [Lean statement](../../lean/MahlerEquations/ArticleII/Results.lean#L75) and [proof](../../lean/development/extensions/CandidateII/Zeros/Opening.lean#L326).

Read the two parts of the Main Theorem together. The pivot gives independence. Without a pivot the rank and the ideal of relations are determined by transport. Theorem 5.6 combines constant and variable weights.

## From the paper to Lean

These 25 entries follow the principal statements in `Main.lean`. The paper link opens the relevant TeX passage. The next two links lead to the formal statement and its proof in the development. Several entries can describe one printed result.

The input column follows the source annotations. The OpenAI library supplies formalized commutative algebra used in Appendix A. A dash indicates that the declaration has no separate input annotation. See the [dependency notes](../../lean/DEPENDENCIES.md).

| Paper | Lean statement | Proof | Input |
|---|---|---|---|
| [Abstract, first statement](opening.tex#L5) | [`opening_series_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L103) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L105) | OpenAI library |
| [Corollary 1.1](opening.tex#L155) | [`universal_example_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L125) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L128) | OpenAI library |
| [Corollary 1.2](opening.tex#L178) | [`weighted_example_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L143) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L146) | OpenAI library |
| [The equation (1.2)](opening.tex#L212) | [`solves_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L174) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L177) | — |
| [The hypotheses of Section 1.2](opening.tex#L237) | [`residual_hypotheses_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L192) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L222) | — |
| [The pivot condition (1.3)](opening.tex#L325) | [`pivot_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L218) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L248) | — |
| [Vertices](opening.tex#L303) | [`vertex_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L226) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L256) | — |
| [The observed numbers](opening.tex#L331) | [`value_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L235) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L265) | — |
| [The observed numbers at any place](specialization.tex#L310) | [`value_at_place_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L245) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L275) | — |
| [Main Theorem, independence](opening.tex#L321) | [`independence_with_pivot`](../../lean/MahlerEquations/ArticleII/Main.lean#L269) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L299) | OpenAI library (through Theorem A.1) |
| [Main Theorem, rank at every point](opening.tex#L338) | [`rank_and_ideal_without_pivot`](../../lean/MahlerEquations/ArticleII/Main.lean#L293) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L324) | OpenAI library (through Theorem A.1) |
| [Remark 4.5](specialization.tex#L310) | [`main_theorem_at_finite_place`](../../lean/MahlerEquations/ArticleII/Main.lean#L331) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L362) | OpenAI library (through Theorem A.1) |
| [Proposition 2.4](local.tex#L154) | [`divisor_class_nonvanishing`](../../lean/MahlerEquations/ArticleII/Main.lean#L377) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L409) | none |
| [The rational functions regular at `0` and at `α`](consequences.tex#L11) | [`regular_value_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L407) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L441) | — |
| [Corollary 5.1](consequences.tex#L7) | [`lifting_of_relations`](../../lean/MahlerEquations/ArticleII/Main.lean#L423) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L457) | OpenAI library (through Theorem A.1) |
| [Corollary 5.1](consequences.tex#L7) | [`lifting_of_relations_at_finite_place`](../../lean/MahlerEquations/ArticleII/Main.lean#L455) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L494) | OpenAI library (through Theorem A.1) |
| [Corollary 5.2](consequences.tex#L41) | [`functions_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L500) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L544) | OpenAI library (through Theorem A.1) |
| [Corollary 5.2, last sentence](consequences.tex#L41) | [`hypertranscendental`](../../lean/MahlerEquations/ArticleII/Main.lean#L522) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L566) | OpenAI library (through Theorem A.1) |
| [The constant equations of Theorem 5.6](consequences.tex#L260) | [`constant_weight_equation`](../../lean/MahlerEquations/ArticleII/Main.lean#L551) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L596) | — |
| [Theorem 5.6](consequences.tex#L273) | [`mixed_weights`](../../lean/MahlerEquations/ArticleII/Main.lean#L569) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L615) | OpenAI library (through Theorem A.1) |
| [Theorem 5.6](consequences.tex#L273) | [`mixed_weights_at_finite_place`](../../lean/MahlerEquations/ArticleII/Main.lean#L609) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L657) | OpenAI library (through Theorem A.1) |
| [The example of Section 1.6](opening.tex#L567) | [`mixed_example_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L654) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L704) | OpenAI library |
| [The ranks (1.7) and the last statement of the example of Section 1.6](opening.tex#L577) | [`mixed_example_ranks`](../../lean/MahlerEquations/ArticleII/Main.lean#L671) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L721) | OpenAI library |
| [Theorem A.1, the bound (A.1)](mult.tex#L49) | [`multiplicity_estimate`](../../lean/MahlerEquations/ArticleII/Main.lean#L699) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L749) | OpenAI library |
| [Theorem A.1, logarithmic bound](mult.tex#L49) | [`multiplicity_estimate_logarithmic`](../../lean/MahlerEquations/ArticleII/Main.lean#L737) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L790) | OpenAI library |

## Reproduce

From the repository root, build this paper with pdfLaTeX and check its Lean entry point independently.

```sh
(cd papers/II && for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)
cd lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleII
```

See the [build guide](../../lean/BUILD.md) for prerequisites and the combined audit. The [source map check](../../tools/reading_map.py) detects moved anchors and declarations. It cannot certify mathematical equivalence.
