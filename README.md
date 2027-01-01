# Mahler equations in several bases

Alberto Ezpondaburu · Private distribution for author review

The manuscripts below are frozen reading copies. The Lean project is a snapshot of the formal development. Human review of the recent additions and a clean verification of this combined export are pending. Nothing here indicates acceptance by a journal or deposit in a preprint archive.

| Manuscript | Reading copy | Sources | Lean statements |
|---|---|---|---|
| I. Rank and Algebraic Relations among Values | [I-R9 · 111 pages](papers/Mahler-I-R9.pdf) | [pdfLaTeX](papers/I/main.tex) | [Article I](lean/MahlerEquations/ArticleI/Main.lean) |
| II. Algebraic Independence via Witt Vectors | [II-R11 · 60 pages](papers/Mahler-II-R11.pdf) | [pdfLaTeX](papers/II/main.tex) | [Article II](lean/MahlerEquations/ArticleII/Main.lean) |

## Reading the formalization

Start with the [declaration index](lean/INDEX.md) and [glossary](lean/GLOSSARY.md). A printed assertion can have several formal versions. Some intermediate arguments remain outside Lean. The [coverage tables](lean/COVERAGE.md) are an earlier baseline, pending reconciliation.

Article I uses Evertse and Matveev. [PublishedInputs.lean](lean/MahlerEquations/ArticleI/PublishedInputs.lean) exposes the published hypotheses. The [supplementary proof sources](lean/THIRD_PARTY.md) are bundled with this combined build. [Trust boundaries](lean/TRUST.md) explains the distinction between stating the inputs and deriving them from imported results. This snapshot does not claim a separate, independently verified provider-free build.

Article II can be built independently. See the [build instructions](lean/BUILD.md) and [verification status](VERIFICATION.md).

## Checking the files

From the repository root, run `shasum -a 256 -c --quiet SHA256SUMS`. To compile either paper, enter `papers/I` or `papers/II` and run the following command three times.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

## Licences

The author's original code is released under [Apache-2.0](LICENSE). The articles and their TeX sources are licensed under [CC BY 4.0](papers/LICENSE.md). Bundled dependencies retain their own [licences and notices](lean/THIRD_PARTY.md).
