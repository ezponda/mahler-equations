# Mahler equations in several bases: Lean 4 formalization

Lean 4 statements and proofs for two articles by Alberto Ezpondaburu Merino:

* **Article I**, *Mahler Equations in Several Bases: Rank and Algebraic Relations among Values*. It studies the values at algebraic points of power
  series that satisfy linear functional equations with several dilations `z ↦ z^d`.
* **Article II**, *Mahler Equations in Several Bases: Algebraic Independence via Witt Vectors*. It studies equations over two bases by a residue test in
  mixed characteristic. The Lean proofs of the two articles are independent of each other.

Lean 4.34.1, Mathlib `d13f23b7`. No proof contains `sorry`, and no axiom is added to the three standard ones of Mathlib.

## The two published inputs of Article I

Some theorems of Article I rest on two results of the literature, as the article says. The Lean statements show them as arguments:

| Input | Published result | Argument in Lean | Statement |
|---|---|---|---|
| (a) | J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984), Corollary 1 | `[ExternalInput.Evertse]` | `EvertseCorollary` |
| (b) | a lower bound for linear forms in logarithms: E. M. Matveev, Izv. Math. 64 (2000), Corollary 2.3 | `[ExternalInput.Logarithms]` | `LogarithmBound` |

Both statements are in `MahlerEquations/ArticleI/ExternalInputs.lean`. `ExternalInput.Evertse` and `ExternalInput.Logarithms` are classes whose only field is the published
statement: the argument is an ordinary hypothesis that Lean passes on by itself. A theorem without these arguments uses neither input.

`MahlerEquations/ArticleI/Supplement.lean` proves both from two Lean libraries by other authors, which are in `third_party/`. With
`import MahlerEquations.ArticleI.Supplement` the arguments are no longer needed. This is a supplement: no other file of the project imports it, and `lake build` does not compile it. The
imported proof of the subspace theorem has not been reviewed as mathematics, see `TRUST.md`.

The table *Methods* in Section 1 of Article I says which results use the two inputs. In Lean they are the arguments above: Theorem A (2), Theorem 2.1 (b) and (c) and Theorem 9.2 (b)
have input (a), and Theorem A (3) has input (b). Theorem A (1), Theorem 2.1 (a), Theorem 9.2 (a) and (c) and Theorem B have none.

**Corollary 1.3.** The note *Verification and methodology* of Article I says that the formalization does not cover Corollary 1.3. It was written before this version, which has the whole
corollary: `infinite_prime_sets`, with the two inputs of the finite results that it extends. The set of primes of the corollary does not depend on them, and the part on the Lambert sums, which is in
the abstract, has no input: `infinite_lambert_subsums`. The article is not changed.

## Where to start

| You want | Open |
|---|---|
| the Lean name, the proof and the inputs of a printed statement | `INDEX.md` |
| the principal theorems, with their statements written out | `MahlerEquations/ArticleI/Main.lean`, `MahlerEquations/ArticleII/Main.lean` |
| what is proved and what is not, and how each formal statement compares with the printed one | `COVERAGE.md` |
| what the proofs rest on | `TRUST.md` |
| the objects of the articles and their Lean names | `GLOSSARY.md` |
| how to compile and check | `BUILD.md` |

To check a principal theorem you need its statement in `Main.lean`, the definitions that it uses (`GLOSSARY.md` gives their files) and the result of the audit. Lean checks the
proofs. After the build, a file with these lines shows a theorem in both forms, and the input:

```lean
import MahlerEquations.ArticleI
open MahlerEquations.ArticleI

#check @symbols_values_of_strict_cover              -- Theorem 6.3, with the argument [ExternalInput.Evertse]
#check @symbols_values_of_strict_cover_of_evertse   -- the same, with the hypothesis (a : EvertseCorollary)
#print EvertseCorollary                             -- input (a)
```

Inside a proof that has `a : EvertseCorollary`, the line `have : ExternalInput.Evertse := ⟨a⟩` makes every theorem that uses input (a) available.

## Folders

| Folder | Contents |
|---|---|
| `MahlerEquations/` | the public theorems: statements and names, with proofs of one line that call `development/`. Only `ExternalInputs.lean`, `MinimalSums.lean` and `PublishedInputs.lean` have longer proofs, which put the two inputs in the form that the proofs use |
| `development/` | the definitions and the proofs, in the order in which they were written. Module and lemma names are internal (`GLOSSARY.md`, last section) |
| `third_party/` | libraries by other authors, with their licences (`THIRD_PARTY.md`) |
| `coverage/` | the printed claims, row by row, with their status and the comparison |
| `verification/`, `scripts/` | the audits of the compiled project with their expected results, and the program that runs every check |

## What is not checked

* **No person has compared the formal statements with the articles.** AI systems (Codex and Claude) wrote the Lean code and made the comparison. Lean checks that the proofs prove the
  formal statements. It does not check that these say what the article prints. In `Main.lean` a line "Difference:" marks each point where a formal statement is not
  literally the printed one. No specialist has reviewed the project.
* **Not every sentence is formalized.** Of the 221 numbered statements and parts of Article I, 218 are proved, some of them from the two inputs. Of the 106 of Article II, 92 are proved. `COVERAGE.md` lists what is missing.

## Licence

Apache 2.0 for the author's files (`LICENSE`). Mathlib and the libraries of `third_party/` have separate licences (`THIRD_PARTY.md`).
