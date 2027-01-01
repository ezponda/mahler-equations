# Work by other authors

| Folder | Origin | Licence | Used by | Changes |
|---|---|---|---|---|
| Mathlib (fetched by Lake) | the Mathlib community, revision `d13f23b7` | Apache 2.0 | both articles | none |
| `third_party/subspace/` | the subspace theorem of "Alpöge–Anonymous–Claude Lean proofs" (Copyright 2026 Levent Alpöge), project 11, in the readable edition of Andrew V. Sutherland | Apache 2.0, `third_party/subspace/LICENSE` and `NOTICE` | Article I | only the modules that are needed; the files are identical, name and content, to those in `Arithmetic_part10of14.tar.gz` and `Arithmetic_part11of14.tar.gz` of that edition |
| `third_party/matveev/` | lean-matveev-theorem v0.1.0 by Javier Cobos del Álamo and contributors, commit `4ecdc9f1` | see `third_party/matveev/LICENSE` and `CITATION.cff` | Article I | adaptation to Lean 4.34.1; trailing spaces removed; a notice of changes on the first line of each file; the adaptation is in `third_party/matveev/port.patch` (which also changes `Matveev/Size.lean`, a module that is not needed here) |
| `third_party/openai/` | OpenAI's Lean mathematics library, the part on Hilbert functions, Gröbner bases and period relations | Apache 2.0, `third_party/openai/LICENSE` | Article II, Appendix A | only the modules that are needed |

None of these authors has reviewed the present project.

Original project code is licensed under the [Apache License 2.0](../LICENSE). The upstream licences and notices above apply to the bundled libraries.
