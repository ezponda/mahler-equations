# Work by other authors

| Folder | Origin | Licence | Used by | Changes |
|---|---|---|---|---|
| Mathlib (fetched by Lake) | the Mathlib community, revision `d13f23b7` | Apache 2.0 | both articles | see the separate CompatSum adaptation below |
| `third_party/subspace/` | the subspace theorem of "Alpöge–Anonymous–Claude Lean proofs" (Copyright 2026 Levent Alpöge), project 11, in the readable edition of Andrew V. Sutherland | Apache 2.0, `third_party/subspace/LICENSE` and `NOTICE` | Article I | only the modules that are needed; the files are identical, name and content, to those in `Arithmetic_part10of14.tar.gz` and `Arithmetic_part11of14.tar.gz` of that edition |
| `third_party/matveev/` | lean-matveev-theorem v0.1.0 by Javier Cobos del Álamo and contributors, commit `4ecdc9f1` | Apache 2.0, [licence](third_party/matveev/LICENSE) and [citation](third_party/matveev/CITATION.cff) | Article I | adaptation to Lean 4.34.1; trailing spaces removed; a notice of changes on the first line of each file; the adaptation is in `third_party/matveev/port.patch` (which also changes `Matveev/Size.lean`, a module that is not needed here) |
| `third_party/openai/` | OpenAI's Lean mathematics library, the part on Hilbert functions, Gröbner bases and period relations | Apache 2.0, `third_party/openai/LICENSE` | Article II, Appendix A | only the modules that are needed |

No endorsement by the upstream authors is implied.

* [OpenAI sources](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) at the revision cited in Article II. The 25 modules are unchanged.
* [Matveev sources](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) and [citation](third_party/matveev/CITATION.cff). The zero-context patch requires `git apply --unidiff-zero` in a disposable copy of that complete upstream revision. The distribution already includes the port. [CompatSum](third_party/matveev/Matveev/CompatSum.lean) is a separate adaptation of Terence Tao’s Mathlib file for v4.36.0. [RS12Weights](third_party/matveev/Matveev/RS12Weights.lean) retains the IEANTN credits.
* [Subspace theorem](https://github.com/AndrewVSutherland/alpoge-anon-claude) and [notice](third_party/subspace/NOTICE).

Original project code is licensed under the [Apache License 2.0](../LICENSE). The upstream licences and notices above apply to the bundled libraries.
