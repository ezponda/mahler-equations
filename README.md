# Mahler equations in several bases

Alberto Ezpondaburu Merino · [ORCID](https://orcid.org/0009-0003-9211-2498)

When do algebraic relations among values of a power series come from relations among the functions themselves? These two papers study the question for equations involving several substitutions of the form $z \mapsto z^d$.

| Paper | PDF | LaTeX | Lean guide |
|---|---|---|---|
| I. Rank and Algebraic Relations among Values | [Mahler-I.pdf](papers/Mahler-I.pdf) | [Source](papers/I/main.tex) | [Statements and proofs](papers/I/README.md) |
| II. Algebraic Independence via Witt Vectors | [Mahler-II.pdf](papers/Mahler-II.pdf) | [Source](papers/II/main.tex) | [Statements and proofs](papers/II/README.md) |

**Paper I** treats constant coefficients. It computes the functional rank and gives conditions under which evaluation at an algebraic point preserves that rank. [Corollary 1.3](papers/I/opening.tex#L479) applies the finite results to infinite sets of primes.

**Paper II** treats polynomial coefficients under arithmetic hypotheses on the coefficients and substitutions. Reduction modulo a prime and Witt vectors give criteria for algebraic independence of values and derivatives. [Theorem Z](papers/II/opening.tex#L58) illustrates the method.

## Formalization

The Lean formalization is partial. Start with the statements for [Paper I](lean/MahlerEquations/ArticleI/Main.lean) or [Paper II](lean/MahlerEquations/ArticleII/Main.lean). The guides above link each principal statement to the corresponding passage in the paper and the underlying proof. [What is formalized](lean/COVERAGE.md) has the status of every numbered statement and what is missing.

Paper I uses two published theorems, of Evertse and of Matveev. In Lean they are hypotheses of the theorems that need them, and Paper I compiles with Mathlib alone. An optional [supplement](lean/MahlerEquations/ArticleI/Supplement.lean) proves both from two libraries by other authors, with the [limits explained here](lean/TRUST.md).

[Verification status](VERIFICATION.md) · [Build instructions](lean/BUILD.md) · [Index of the printed statements](lean/INDEX.md) · [External inputs](lean/TRUST.md)

## Reproduction

From the repository root, check file integrity and the links between the manuscripts and Lean with Python 3.11 or later and `shasum`.

```sh
shasum -a 256 -c --quiet SHA256SUMS
python3 -B tools/reading_map.py
(cd lean && python3 -B scripts/check_sources.py && python3 -B scripts/check_coverage.py)
```

To typeset a paper, run the following in `papers/I` or `papers/II`. The output is `main.pdf`.

```sh
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

## Citation and licences

Cite each paper by its title, author and date. For the Lean code, include the Git commit and see [CITATION.cff](CITATION.cff).

The manuscripts and their LaTeX sources are licensed under [CC BY 4.0](papers/LICENSE.md). The author's original code is licensed under [Apache 2.0](LICENSE). [Third-party licences and notices](lean/THIRD_PARTY.md) apply to the bundled libraries.
