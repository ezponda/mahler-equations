# Mahler equations in several bases: Lean 4 formalization

Lean 4 statements and proofs for two articles.

* **Article I** studies the values at algebraic points of power series that satisfy linear functional
  equations with several dilations `z ↦ z^d`: rank preservation, explicit lower bounds, families of
  exponents.
* **Article II** studies equations over a two-letter base with a mixed characteristic residue test:
  algebraic independence of values, derivatives and parameters, and zero tests.

## Where to start

| You want | Open |
|---|---|
| the principal theorems of Article I | `MahlerEquations/ArticleI/Main.lean` |
| the principal theorems of Article II | `MahlerEquations/ArticleII/Main.lean` |
| the other numbered results that are proved | `MahlerEquations/Article{I,II}/Results.lean` |
| examples, remarks and steps of the text, cited in `COVERAGE.md` by their internal names | the modules imported by `MahlerEquations/Article{I,II}/Further.lean` |
| the current list of declarations | [INDEX.md](INDEX.md) |
| historical proof coverage by statement | `COVERAGE.md` |
| what the proofs rest on besides Mathlib | `TRUST.md`, `DEPENDENCIES.md` |
| the objects of the articles and their Lean names | `GLOSSARY.md` |
| how to compile and check | `BUILD.md` |

To check a theorem you need its statement in `Main.lean`, the definitions it uses (listed in the
glossary at the top of that file), and the result of the audits. The proofs need not be read: Lean
checks them. What Lean does not check is that the formal statement says what the article prints.
`Main.lean` therefore writes the statements out as far as possible, and a line "Difference:" marks each
point where the formal statement is not literally the printed one.

## Folders

| Folder | Contents |
|---|---|
| `MahlerEquations/` | the public statements; every proof there is one line that calls the development |
| `development/` | the proofs, in the order in which they were written. Module and lemma names there are internal: many are codes such as `II241` or `I4Base`, and nothing in them needs to be read to use the results |
| `third_party/` | proofs by other authors, with their licences: see `THIRD_PARTY.md` |
| `verification/` | the theorems that show which published inputs suffice, and the audits |
| `coverage/` | the table that compares each printed claim with Lean |

## Two warnings

1. Some results of Article I use the subspace theorem and a lower bound for linear forms in logarithms.
   Lean proofs of both by other authors are included, so these results have no unproved hypothesis. The
   proof of the subspace theorem has 2,700 modules, and we have not reviewed it as mathematics. `TRUST.md`
   lists the theorems that depend on it, and gives for them a version whose hypothesis is the
   published theorem.
2. Coverage is partial. [COVERAGE.md](COVERAGE.md) records the historical baseline. The [declaration index](INDEX.md) reflects the sources in this snapshot. Final clean verification is pending.
