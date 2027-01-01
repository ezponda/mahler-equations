# Verification status

The accompanying Lean development covers selected results. A clean build and an audit of this exact combined distribution remain outstanding. The printed arguments are independent of the formalization.

## Scope of the proofs

* **[Paper I](papers/I/README.md).** The formalization includes Theorems A and B, Theorem 2.1 and all three parts of Theorem 9.2. For 9.2(b), the [principal statement](lean/MahlerEquations/ArticleI/Main.lean#L663) assumes Lemma 3.3. [PublishedInputs.lean](lean/MahlerEquations/ArticleI/PublishedInputs.lean) gives a deduction from Evertse’s corollary and a version using the bundled subspace theorem. The imported proof of that stronger theorem has not been independently reviewed here. This distribution does not include a Lean proof of Corollary 1.3.
* **[Paper II](papers/II/README.md).** The principal statements include both parts of the Main Theorem and Theorem 5.6. [Results.lean](lean/MahlerEquations/ArticleII/Results.lean#L75) includes Theorem Z. In Section 4.5, the [fixed second parameter argument](lean/development/extensions/CandidateII/Joint/FixedSecondParameter.lean#L18) assumes a rational parameter in Lean. The [paper](papers/II/specialization.tex#L289) allows an algebraic one. For [Proposition 6.5](lean/MahlerEquations/ArticleII/Results.lean#L267), the formalization describes a finite set of exceptional points. Computing the centres lies outside its scope.

## Reading the counts

| Resource | Entries | What it records |
|---|---:|---|
| [Declaration index](lean/INDEX.md) | 306 | Statements and aliases exposed by the two articles |
| [Public audit](lean/verification/PublicAudit.lean) | 304 | Names selected for the axiom and dependency checks |
| [Selected statements](lean/THEOREMS.md) | 172 | A reading list drawn from [theorems.json](lean/theorems.json) |
| [I](papers/I/README.md) and [II](papers/II/README.md) guides | 29 + 25 | Links from the papers to the principal statements and proofs |

The public audit omits two indexed equivalences, `evertseCorollary_iff` and `logarithmBound_iff`. Both appear in [PublishedInputs.lean](lean/MahlerEquations/ArticleI/PublishedInputs.lean). Several names can correspond to one printed result. The [historical coverage tables](lean/COVERAGE.md) refer to an earlier development and cannot establish a current coverage percentage.

## Reproducing the checks

The [paper checksums](papers/SHA256SUMS) cover both PDFs and 37 LaTeX files. The [repository checksums](SHA256SUMS) cover all tracked files except the checksum list itself. See the [README](README.md) for the commands.

The static source check examines 5,387 project modules and tests import isolation. See the [build guide](lean/BUILD.md) for the separate compilation and audit steps using Lean 4.34.1 and the [pinned Mathlib revision](lean/lakefile.toml). The audits check formal declarations and dependencies. Comparing their hypotheses and conclusions with the manuscripts is a separate task.
