# Libraries and how they depend on each other

`TRUST.md` says which published theorems the results rest on. This file describes the code.

## From outside

| What | Version | How it enters |
|---|---|---|
| Lean | 4.34.1 (`lean-toolchain`) | compiler and checker |
| Mathlib | revision `d13f23b7` (`lakefile.toml`, `lake-manifest.json`) | fetched by Lake; both articles |
| a subspace theorem | copy in `third_party/subspace/` | Article I, for input (a) |
| a bound for linear forms in logarithms | copy in `third_party/matveev/` | Article I, for input (b) |
| commutative algebra from OpenAI's library | copy in `third_party/openai/` | Article II: Appendix A, and some lemmas on polynomials |

Origins, licences and changes are in `THIRD_PARTY.md`. The three copies contain only the modules that are needed.

## Inside

```
                             Mathlib
                                |
                       development/common
                  (words, logarithms, linear algebra)
              ________________|_________________
             |                                  |
   ARTICLE I                              ARTICLE II
   development/article-one-base           third_party/openai
   third_party/subspace                         |
   third_party/matveev                    development/article-two
             |                                  |
   development/article-one                      |
             |                                  |
   development/extensions                 development/extensions
   (CandidateI and others)                (CandidateII and others)
             |                                  |
   MahlerEquations/ArticleI               MahlerEquations/ArticleII
```

No module of Article II imports a module of Article I, nor conversely. They share only `development/common` and Mathlib.

The source check counts 4,670 project modules reachable from Article I and 696 from Article II. The counts include shared dependencies and exclude Mathlib. The full package declares 5,387 project modules, including verification targets.

## Where the imported proofs enter Article I

Few declarations name the imported libraries directly.

| Input | Declaration | File |
|---|---|---|
| (a) | `I4Descenso.arithmetic` | `development/article-one/ArticleOne/I4DescensoEv.lean` |
| (a) | `Check103.published`, `Check103.rational` | `development/article-one/ArticleOne/Subspace103.lean` |
| (a) | `ArticleI.Manuscript.reciprocalWithReleasedProvider` | `development/article-one-base/ArticleIReciprocalWithReleasedProvider.lean` |
| (a) | `ArticleI.R2D1.reciprocalRankAndIdeal` | `development/article-one-base/ArticleIFrozen/Endpoints.lean` |
| (b) | `Port103.provider`, `Port103.realQ` | `development/article-one/ArticleOne/Endpoints.lean` |

Every use of the subspace theorem or of Matveev's bound in a public theorem passes through one of them. One more
declaration, `InputB104.inputB`, proves input (b) as the article prints it; no other theorem uses it.
The versions in `MahlerEquations/ArticleI/PublishedInputs.lean` take `EvertseCorollary` or `LogarithmBound` as a hypothesis
at those points instead. The files in `verification/` contain their proofs.

A module can import a library that its theorems do not use. For this reason a table of imports does not show which
theorems depend on the subspace theorem; the graph of constants does, and `TRUST.md` is based on that graph.

## What is not used

* The project adds no axiom and contains no `sorry`, no `native_decide` and no `unsafe` or `partial` definition.
* 270 finite computations are checked by the kernel with `decide +kernel`, all of them in `third_party/matveev`. They add no
  axiom.
