# Work by other authors

| What | Origin | Licence | Used by | Changes |
|---|---|---|---|---|
| Mathlib, fetched by Lake with the packages that it requires | [the Mathlib community](https://github.com/leanprover-community/mathlib4), revision `d13f23b723b8a846827a245b89c10fc7d3f11612` | Apache 2.0 | everything | none |
| `third_party/subspace/` | the subspace theorem of "Alpöge–Anonymous–Claude Lean proofs" (Copyright 2026 Levent Alpöge), project 11, in the [readable edition of Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude) | Apache 2.0, `third_party/subspace/LICENSE` and `NOTICE` | only `MahlerEquations/ArticleI/Supplement.lean` | only the modules that are needed; the files are identical, name and content, to those in `original/Arithmetic_part10of14.tar.gz` and `original/Arithmetic_part11of14.tar.gz` of that edition (git blobs `e7e7ce4d` and `65a6ed8d`) |
| `third_party/matveev/` | [lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) v0.1.0 by Javier Cobos del Álamo and contributors, commit `4ecdc9f1` | `third_party/matveev/LICENSE` and `CITATION.cff` | only `MahlerEquations/ArticleI/Supplement.lean` | adaptation to Lean 4.34.1; trailing spaces removed; a notice of changes on the first line of each file; the adaptation is in `third_party/matveev/port.patch` (which also changes `Matveev/Size.lean`, a module that is not needed here) |
| `third_party/openai/` | the Lean library of [openai/math](https://github.com/openai/math), commit `0364b3e0`, folder `lean/`: the part on Hilbert functions, Gröbner bases and period relations | Apache 2.0, `third_party/openai/LICENSE` | only Article II | only the 25 modules that are needed; the files are identical to those of that commit |

None of these authors has reviewed the present project.
