# Verification status

The accompanying Lean development covers selected results. The printed arguments are independent of the formalization. Lean checks the proofs of the formal statements. Whether these say what the papers print is a separate comparison, made so far by AI systems and not by a person.

## Scope of the proofs

* **[Paper I](papers/I/README.md).** The formalization includes Theorems A and B, Theorem 2.1, all three parts of Theorem 9.2 and [Corollary 1.3](lean/MahlerEquations/ArticleI/Main.lean#L459). The theorems of Evertse and Matveev are hypotheses of the results that use them. [PublishedInputs.lean](lean/MahlerEquations/ArticleI/PublishedInputs.lean) writes them as ordinary hypotheses and derives Theorem 9.2(b) from Evertse’s corollary. The optional [Supplement.lean](lean/MahlerEquations/ArticleI/Supplement.lean) proves both from two bundled libraries. The imported proof of the effective subspace theorem, which is stronger than Evertse’s corollary, has not been independently reviewed here.
* **[Paper II](papers/II/README.md).** The principal statements include both parts of the Main Theorem, Theorem 5.6 and [Theorem Z](lean/MahlerEquations/ArticleII/Main.lean#L784). In Section 4.5, the [fixed second parameter argument](lean/development/extensions/CandidateII/Joint/FixedSecondParameter.lean#L6) assumes a rational parameter in Lean. The [paper](papers/II/specialization.tex#L289) allows an algebraic one. For [Proposition 6.5](lean/MahlerEquations/ArticleII/Results.lean#L339), the formalization describes a finite set of exceptional points. Computing the centres lies outside its scope.

**Corollary 1.3 and the note in Paper I.** The printed note *Verification and methodology* says that the formalization does not cover Corollary 1.3. That was the case when the paper was submitted. This version of the Lean sources covers the whole corollary, and the sentence of the abstract on continuum many independent sums. The paper has not been changed.

## Evidence

| Item | Result |
|---|---|
| Manuscripts | Both PDFs and the 37 LaTeX files match the [paper checksums](papers/SHA256SUMS) and are those of revision `dbe7769`, byte for byte. |
| Lean sources | One source tree of 5388 files: both papers, the supplement of Paper I and the libraries that they use. Lean 4.34.1, Mathlib `d13f23b7`. |
| Clean builds | This tree, from no compiled file of the project (Mathlib taken already compiled): `lake build` exit 0, 2509 modules, 1 h 13 min, peak 13.5 GB; then `lake build MahlerEquations.ArticleI.Supplement` exit 0, 2876 more modules, 1 h 29 min, peak 13.1 GB. Article I alone, with and without the supplement, was also built from nothing. Two threads, on an Apple laptop with 36 GB of memory. |
| Audits | `scripts/verify.sh --supplement` exit 0, 2 min: 371 public theorems of Article I, 146 of Article II and 24 of the supplement. The audits compute the axioms, the published inputs and the libraries that each theorem reaches, and agree with the tables. |
| Negative controls | Thirteen altered copies of each of the three clean builds were rejected by the step that should reject them: a changed file, a proof with `sorry`, an input as an axiom, an import of each library of the supplement, four false entries in the tables, an input added to a theorem or hidden in another hypothesis, and a module of the supplement reached by Article I. |

Every public theorem uses at most the axioms `propext`, `Classical.choice` and `Quot.sound`. [TRUST.md](lean/TRUST.md) says which theorems use a published input or a library by other authors.

## Reading the counts

| Resource | Entries | What it records |
|---|---:|---|
| [Index](lean/INDEX.md), Paper I | 274 | Lean names of printed statements. Several names can correspond to one printed result |
| [Index](lean/INDEX.md), Paper II | 121 | The same for Paper II |
| [I](papers/I/README.md) and [II](papers/II/README.md) guides | 36 + 30 | Links from the papers to the principal statements and proofs |
| [Coverage](lean/COVERAGE.md), Paper I | 218 of 221 | Numbered statements and their parts that are proved, some of them from the two published inputs |
| [Coverage](lean/COVERAGE.md), Paper II | 92 of 106 | The same for Paper II |

[COVERAGE.md](lean/COVERAGE.md) lists what is missing, and separates the numbered statements from assertions in the running text and from steps of proofs. It also lists published inputs, conjectures, expository statements and algorithms, which are not counted as formalized.

## Reproducing the checks

The [paper checksums](papers/SHA256SUMS) cover both PDFs and 37 LaTeX files. The [repository checksums](SHA256SUMS) cover all tracked files except the checksum list itself. See the [README](README.md) for the commands.

The [build guide](lean/BUILD.md) has the compilation and the audits, with their times. [verify.sh](lean/scripts/verify.sh) checks the sources, the isolation of the imports, the axioms and the published inputs of every public theorem, and the coverage tables. The names of earlier versions of the Lean sources still work, see [OldNames.lean](lean/MahlerEquations/ArticleI/OldNames.lean).
