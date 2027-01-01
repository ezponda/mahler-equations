# Mahler equations in several bases

Alberto Ezpondaburu · Private distribution for author review

These papers study algebraic relations among values of functions satisfying Mahler equations with several substitutions. The first paper studies rank preservation. The second uses reduction modulo a prime and Witt vectors to handle coefficients that are polynomials in the argument.

**Review status.** The Article I candidate adds Corollary 1.3 on infinite prime sets. Its Lean proof is pending. Article II is unchanged. Author review of the additions and a clean verification of this combined Lean export are pending. See [verification status](VERIFICATION.md) before citing coverage.

| Manuscript | Reading copy | Sources | Paper → statement → proof |
|---|---|---|---|
| I. Rank and Algebraic Relations among Values | [I-R9.5 · 111 pages](papers/Mahler-I-R9.pdf) | [pdfLaTeX](papers/I/main.tex) | [29 entries](papers/I/README.md) |
| II. Algebraic Independence via Witt Vectors | [II-R11.2 · 60 pages](papers/Mahler-II-R11.pdf) | [pdfLaTeX](papers/II/main.tex) | [25 entries](papers/II/README.md) |

## Reading the formalization

The guides above link the original TeX, the public Lean statement and its proof. For example, compare [Theorem A](papers/I/opening.tex#L102) with [its formal statement](lean/MahlerEquations/ArticleI/Main.lean#L244) and [the proof](lean/development/extensions/CandidateI/Principal.lean#L266). For Article II, the [Main Theorem](papers/II/opening.tex#L316) has separate formalizations [with a pivot](lean/MahlerEquations/ArticleII/Main.lean#L269) and [without a pivot](lean/MahlerEquations/ArticleII/Main.lean#L293).

**Lean 4.34.1** · [Mathlib revision](lean/lakefile.toml) · [Article I statements](lean/MahlerEquations/ArticleI/Main.lean) · [Article II statements](lean/MahlerEquations/ArticleII/Main.lean)

Start with the [declaration index](lean/INDEX.md) and [glossary](lean/GLOSSARY.md). A printed assertion can have several formal versions. Some intermediate arguments remain outside Lean. The [coverage tables](lean/COVERAGE.md) are an earlier baseline, pending reconciliation.

Article I uses Evertse and Matveev. [PublishedInputs.lean](lean/MahlerEquations/ArticleI/PublishedInputs.lean) exposes the published hypotheses. The [supplementary proof sources](lean/THIRD_PARTY.md) are bundled with this combined build. [Trust boundaries](lean/TRUST.md) explains the distinction between stating the inputs and deriving them from imported results. This snapshot does not claim a separate, independently verified provider-free build.

Article II can be built independently. See the [build instructions](lean/BUILD.md) and [verification status](VERIFICATION.md).

## Checking the files

Run these lightweight checks from the repository root before starting Lean.

```sh
shasum -a 256 -c --quiet SHA256SUMS
python3 -B tools/reading_map.py
python3 -B lean/scripts/check_sources.py
```

To compile either paper, enter `papers/I` or `papers/II` and run the following command three times.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

## Licences

The author's original code is released under [Apache-2.0](LICENSE). The articles and their TeX sources are licensed under [CC BY 4.0](papers/LICENSE.md). Bundled dependencies retain their own [licences and notices](lean/THIRD_PARTY.md).
