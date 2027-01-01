# Mahler equations in several bases: Lean 4 formalization

[Paper I](../papers/Mahler-I.pdf) studies rank preservation for equations with constant coefficients. [Paper II](../papers/Mahler-II.pdf) treats polynomial coefficients using reduction modulo a prime. The formalization covers selected results from both papers.

## Where to start

| Paper | Statements | Further results | Correspondence with the paper |
|---|---|---|---|
| I | [Main](MahlerEquations/ArticleI/Main.lean) | [Results](MahlerEquations/ArticleI/Results.lean) | [Guide](../papers/I/README.md) |
| II | [Main](MahlerEquations/ArticleII/Main.lean) | [Results](MahlerEquations/ArticleII/Results.lean) | [Guide](../papers/II/README.md) |

See the [build instructions](BUILD.md), [declaration index](INDEX.md), [glossary](GLOSSARY.md) and [verification status](../VERIFICATION.md). The comments headed “Difference” in the principal files describe differences between the formal and printed statements.

## Dependencies

[PublishedInputs.lean](MahlerEquations/ArticleI/PublishedInputs.lean) states the external inputs for Paper I explicitly. [TRUST.md](TRUST.md) explains the role of the bundled proofs, including the stronger subspace theorem. For Paper II, the commutative algebra used in Appendix A is supplied by the library in `third_party/openai/`. See [dependencies](DEPENDENCIES.md) and [licences](THIRD_PARTY.md).

## Folders

| Folder | Contents |
|---|---|
| `MahlerEquations/` | Public statements, proofs and aliases |
| `development/` | Underlying proofs and shared definitions |
| `third_party/` | Bundled libraries and attribution notices |
| `verification/` | Dependency checks and audits |
| `coverage/` | [Historical comparison](COVERAGE.md) with an earlier revision |
