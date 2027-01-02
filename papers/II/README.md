# Article II · Algebraic Independence via Witt Vectors

[Read the paper](../Mahler-II.pdf) · [TeX source](main.tex) · [Verification status](../../VERIFICATION.md) · [Full Lean index](../../lean/INDEX.md)

Start with the test on zeros in [Theorem Z](opening.tex#L58). Compare its [proof in Section 6.3](profiles.tex#L269) with the [Lean statement](../../lean/MahlerEquations/ArticleII/Main.lean#L784) and [proof](../../lean/development/extensions/CandidateII/Zeros/Opening.lean#L326).

Read the two parts of the Main Theorem together. The pivot gives independence. Without a pivot the rank and the ideal of relations are determined by transport. Theorem 5.6 combines constant and variable weights.

## From the paper to Lean

These 30 entries are the statements of `Main.lean`, in the order of that file. The paper link opens the relevant TeX passage. The next two links lead to the formal statement and its proof in the development. Several entries can describe one printed result. The [full index](../../lean/INDEX.md) has every numbered statement.

The input column comes from the audit of the compiled proofs. “OpenAI library” means that the proof uses the formalized commutative algebra of that library, through the multiplicity estimate of Appendix A or the coefficients of Section 5; “none” means that it does not. No theorem has a published result as a hypothesis. See [what the results rest on](../../lean/TRUST.md).

| Paper | Lean statement | Proof | Input |
|---|---|---|---|
| [Abstract, first statement](opening.tex#L5) | [`opening_series_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L103) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L105) | OpenAI library |
| [Corollary 1.1](opening.tex#L157) | [`universal_example_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L125) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L128) | OpenAI library |
| [Corollary 1.2](opening.tex#L180) | [`weighted_example_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L143) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L146) | OpenAI library |
| [The equation (1.2)](opening.tex#L217) | [`solves_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L174) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L177) | none |
| [The hypotheses of Section 1.2](opening.tex#L242) | [`residual_hypotheses_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L192) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L222) | none |
| [The pivot condition (1.3)](opening.tex#L318) | [`pivot_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L218) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L248) | none |
| [Vertices](opening.tex#L296) | [`vertex_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L226) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L256) | none |
| [The observed numbers](opening.tex#L324) | [`value_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L235) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L265) | none |
| [The observed numbers at any place](specialization.tex#L310) | [`value_at_place_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L245) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L275) | none |
| [Main Theorem, independence](opening.tex#L314) | [`independence_with_pivot`](../../lean/MahlerEquations/ArticleII/Main.lean#L274) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L304) | OpenAI library |
| [Main Theorem, rank at every point](opening.tex#L331) | [`rank_and_ideal_without_pivot`](../../lean/MahlerEquations/ArticleII/Main.lean#L298) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L329) | OpenAI library |
| [Remark 4.5](specialization.tex#L310) | [`main_theorem_at_finite_place`](../../lean/MahlerEquations/ArticleII/Main.lean#L337) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L368) | OpenAI library |
| [Proposition 2.4](local.tex#L162) | [`divisor_class_nonvanishing`](../../lean/MahlerEquations/ArticleII/Main.lean#L383) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L415) | none |
| [The rational functions regular at `0` and at `α`](consequences.tex#L11) | [`regular_value_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L413) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L447) | none |
| [Corollary 5.1](consequences.tex#L7) | [`lifting_of_relations`](../../lean/MahlerEquations/ArticleII/Main.lean#L429) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L463) | OpenAI library |
| [Corollary 5.1](consequences.tex#L7) | [`lifting_of_relations_at_finite_place`](../../lean/MahlerEquations/ArticleII/Main.lean#L461) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L500) | OpenAI library |
| [Corollary 5.2](consequences.tex#L41) | [`functions_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L506) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L550) | OpenAI library |
| [Corollary 5.2, last sentence](consequences.tex#L41) | [`hypertranscendental`](../../lean/MahlerEquations/ArticleII/Main.lean#L528) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L572) | OpenAI library |
| [The constant equations of Theorem 5.6](consequences.tex#L264) | [`constant_weight_equation`](../../lean/MahlerEquations/ArticleII/Main.lean#L557) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L602) | none |
| [Theorem 5.6](consequences.tex#L277) | [`mixed_weights`](../../lean/MahlerEquations/ArticleII/Main.lean#L575) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L621) | OpenAI library |
| [Theorem 5.6](consequences.tex#L277) | [`mixed_weights_at_finite_place`](../../lean/MahlerEquations/ArticleII/Main.lean#L615) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L663) | OpenAI library |
| [The example of Section 1.6](opening.tex#L560) | [`mixed_example_algebraicIndependent`](../../lean/MahlerEquations/ArticleII/Main.lean#L660) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L710) | OpenAI library |
| [The ranks (1.7) and the last statement of the example of Section 1.6](opening.tex#L570) | [`mixed_example_ranks`](../../lean/MahlerEquations/ArticleII/Main.lean#L677) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L727) | OpenAI library |
| [Theorem A.1, the bound (A.1)](mult.tex#L48) | [`multiplicity_estimate`](../../lean/MahlerEquations/ArticleII/Main.lean#L705) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L755) | OpenAI library |
| [Theorem A.1, the logarithmic bound uniform in the dimension](mult.tex#L48) | [`multiplicity_estimate_logarithmic`](../../lean/MahlerEquations/ArticleII/Main.lean#L743) | [proof](../../lean/development/extensions/CandidateII/Principal.lean#L796) | OpenAI library |
| [Theorem Z](opening.tex#L58) | [`zero_test`](../../lean/MahlerEquations/ArticleII/Main.lean#L784) | [proof](../../lean/development/extensions/CandidateII/Zeros/Opening.lean#L326) | OpenAI library |
| [The holomorphic solution of (1.2)](opening.tex#L235) | [`holomorphic_solution_iff`](../../lean/MahlerEquations/ArticleII/Main.lean#L814) | [proof](../../lean/development/extensions/CandidateII/Bridge/ParameterTaylor.lean#L173) | none |
| [Only holomorphy in `z` is assumed](opening.tex#L235) | [`holomorphic_solution_iff_at_fixed_parameters`](../../lean/MahlerEquations/ArticleII/Main.lean#L828) | [proof](../../lean/development/extensions/CandidateII/Bridge/HolomorphicMain.lean#L83) | none |
| [Main Theorem, independence, for the holomorphic solutions](opening.tex#L314) | [`independence_for_holomorphic_solutions`](../../lean/MahlerEquations/ArticleII/Main.lean#L848) | [proof](../../lean/development/extensions/CandidateII/Bridge/ParameterTaylor.lean#L512) | OpenAI library |
| [Main Theorem, rank at every point, for the holomorphic solutions](opening.tex#L331) | [`rank_for_holomorphic_solutions`](../../lean/MahlerEquations/ArticleII/Main.lean#L877) | [proof](../../lean/development/extensions/CandidateII/Bridge/HolomorphicMain.lean#L102) | OpenAI library |

## Reproduce

From the repository root, build this paper with pdfLaTeX and check its Lean entry point independently.

```sh
(cd papers/II && for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)
cd lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleII
```

See the [build guide](../../lean/BUILD.md) for prerequisites and the audits. The [source map check](../../tools/reading_map.py) detects moved anchors and declarations. It cannot certify mathematical equivalence.
